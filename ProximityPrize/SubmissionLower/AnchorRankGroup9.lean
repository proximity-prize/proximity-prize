import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_57_26 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 863 1751 2668) (quad 4440 6263 8138 10860)) (n (quad 13654 16522 20225 24019) (quad 27906 32613 37427 42350))) (n (n (quad 48075 53920 59887 66635) (quad 73513 80523 88290 96194)) (n (quad 104237 113010 121924 130981) (quad 140739 150640 160688 171406)))) (n (n (n (quad 182270 193282 204935 216733) (quad 228683 241240 253945 266801)) (n (quad 280235 293815 307550 321829) (quad 336257 350839 365936 381180))) (n (n (quad 396582 412465 428498 444688) (quad 461330 478120 495071 512440)) (n (quad 529960 547640 565709 583927) (quad 602309 621046 639935 658987))))) (n (n (n (n (quad 678365 697893 717588 737575) (quad 757715 778021 798590 819310)) (n (quad 840200 861319 882592 904034) (quad 925676 947470 969437 991570))) (n (n (quad 1013858 1036318 1058915 1081666) (quad 1104561 1127592 1150749 1174050)) (n (quad 1197459 1220994 1244646 1268406) (quad 1292266 1316218 1340254 1364367)))) (n (n (n (quad 1388550 1412796 1437099 1461453) (quad 1485852 1510291 1534765 1559269)) (n (quad 1583799 1608351 1632921 1657506) (quad 1682103 1706709 1731322 1755940))) (n (n (quad 1780561 1805184 1829808 1854432) (quad 1879056 1903680 1928304 1952928)) (n (quad 1977552 2002176 2026800 2051424) (quad 2076048 2100672 2125296 2149920)))))) (quadraticTree 7 2174544 24624 0)) (quadraticTree 8 5326416 24624 0)) (quadraticTree 9 11630160 24624 0))
def tailRank_57_26 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11934 13582 15392 17375)))) (n (n (n (quad 19539 21895 24451 27219) (quad 30206 33425 36883 40592)) (n (quad 44560 48799 53316 58124) (quad 63230 68646 74380 80444))) (n (n (quad 86845 93596 100704 108181) (quad 116035 124278 132917 141965)) (n (quad 151429 161321 171649 182425) (quad 193656 205355 217529 230190))))) (n (n (n (n (quad 243346 257009 271186 285890) (quad 301128 316912 333250 350154)) (n (quad 367631 385694 404350 423611) (quad 443485 463984 485115 506891))) (n (n (quad 529319 552411 576175 600622) (quad 625760 651600 678150 705420)) (n (quad 733419 762156 791640 821880) (quad 852884 884660 917216 950559)))) (n (n (n (quad 984696 1019634 1055379 1091937) (quad 1129314 1167515 1206545 1246409)) (n (quad 1287111 1328655 1371045 1414284) (quad 1458375 1503321 1549124 1595786))) (n (n (quad 1643309 1691694 1740942 1791054) (quad 1842030 1893870 1946574 2000142)) (n (quad 2054574 2109870 2166030 2223054) (quad 2280942 2339694 2399310 2459790)))))) (quadraticTree 7 2521134 62208 864)) (quadraticTree 8 17506350 172800 864)) (quadraticTree 9 89944110 393984 864))
theorem rank_eq_57_26 : buildWUTables 57 26 = (baseRank_57_26, tailRank_57_26) := by
  decide +kernel
private theorem baseStats_57_26 : tailBase 57 26 = (24624, 977328, 802458, 42090048) := by decide +kernel
private theorem plateStats_57_26 : tailPlate 57 26 = (864, 32580) := by decide +kernel
theorem groupStats_160_57_26 : statsWU 160 57 26 = (114480, 10726704, 4190778, 1180880064) :=
  statsWU_of_cached (by decide) baseStats_57_26 plateStats_57_26 (by decide +kernel)
theorem groupStats_161_57_26 : statsWU 161 57 26 = (115344, 10865808, 4223358, 1203275808) :=
  statsWU_of_cached (by decide) baseStats_57_26 plateStats_57_26 (by decide +kernel)
theorem groupStats_174_57_26 : statsWU 174 57 26 = (126576, 12752784, 4646898, 1520445024) :=
  statsWU_of_cached (by decide) baseStats_57_26 plateStats_57_26 (by decide +kernel)
theorem groupStats_230_57_26 : statsWU 230 57 26 = (174960, 22550544, 6471378, 3517131744) :=
  statsWU_of_cached (by decide) baseStats_57_26 plateStats_57_26 (by decide +kernel)

def baseRank_58_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 899 1826 2780) (quad 4629 6531 8484 11325)) (n (quad 14241 17229 21095 25055) (quad 29105 34020 39045 44175))) (n (n (quad 50154 56256 62475 69524) (quad 76706 84014 92130 100386)) (n (quad 108774 117945 127260 136710) (quad 146915 157265 167750 178960)))) (n (n (n (quad 190315 201805 213990 226320) (quad 238785 251915 265190 278600)) (n (quad 292645 306835 321160 336090) (quad 351165 366375 382160 398090))) (n (n (quad 414155 430765 447520 464410) (quad 481815 499365 517050 535220)) (n (quad 553535 571985 590890 609940) (quad 629125 648735 668490 688380))))) (n (n (n (n (quad 708665 729095 749660 770590) (quad 791665 812875 834420 856110)) (n (quad 877935 900065 922340 944750) (quad 967435 990265 1013230 1036440))) (n (n (quad 1059795 1083285 1106990 1130840) (quad 1154825 1178995 1203310 1227760)) (n (quad 1252365 1277115 1302000 1327011) (quad 1352139 1377375 1402711 1428139)))) (n (n (n (quad 1453651 1479240 1504899 1530621) (quad 1556400 1582230 1608105 1634020)) (n (quad 1659970 1685950 1711956 1737984) (quad 1764030 1790091 1816164 1842246))) (n (n (quad 1868335 1894429 1920526 1946625) (quad 1972725 1998825 2024925 2051025)) (n (quad 2077125 2103225 2129325 2155425) (quad 2181525 2207625 2233725 2259825)))))) (quadraticTree 7 2285925 26100 0)) (quadraticTree 8 5626725 26100 0)) (quadraticTree 9 12308325 26100 0))
def tailRank_58_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17390)))) (n (n (n (quad 19565 21935 24510 27300) (quad 30315 33565 37060 40810)) (n (quad 44825 49115 53690 58560) (quad 63735 69225 75040 81190))) (n (n (quad 87685 94535 101750 109340) (quad 117315 125685 134460 143650)) (n (quad 153265 163315 173810 184760) (quad 196175 208065 220440 233310))))) (n (n (n (n (quad 246685 260575 274990 289940) (quad 305435 321485 338100 355290)) (n (quad 373065 391435 410410 430000) (quad 450215 471065 492560 514710))) (n (n (quad 537525 561015 585190 610060) (quad 635635 661925 688940 716690)) (n (quad 745185 774435 804450 835239) (quad 866811 899175 932339 966311)))) (n (n (n (quad 1001099 1036710 1073151 1110429) (quad 1148550 1187520 1227345 1268030)) (n (quad 1309580 1352000 1395294 1439466) (quad 1484520 1530459 1577286 1625004))) (n (n (quad 1673615 1723121 1773524 1824825) (quad 1877025 1930125 1984125 2039025)) (n (quad 2094825 2151525 2209125 2267625) (quad 2327025 2387325 2448525 2510625)))))) (quadraticTree 7 2573625 63900 900)) (quadraticTree 8 18068025 179100 900)) (quadraticTree 9 93293625 409500 900))
theorem rank_eq_58_29 : buildWUTables 58 29 = (baseRank_58_29, tailRank_58_29) := by
  decide +kernel
private theorem baseStats_58_29 : tailBase 58 29 = (26100, 1054875, 870145, 46242675) := by decide +kernel
private theorem plateStats_58_29 : tailPlate 58 29 = (900, 34655) := by decide +kernel
theorem groupStats_151_58_29 : statsWU 151 58 29 = (110700, 9895575, 4127715, 1032382575) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_152_58_29 : statsWU 152 58 29 = (111600, 10032375, 4162370, 1053176175) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_153_58_29 : statsWU 153 58 29 = (112500, 10170075, 4197025, 1074244275) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_154_58_29 : statsWU 154 58 29 = (113400, 10308675, 4231680, 1095588675) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_155_58_29 : statsWU 155 58 29 = (114300, 10448175, 4266335, 1117211175) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_156_58_29 : statsWU 156 58 29 = (115200, 10588575, 4300990, 1139113575) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_157_58_29 : statsWU 157 58 29 = (116100, 10729875, 4335645, 1161297675) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_160_58_29 : statsWU 160 58 29 = (118800, 11159175, 4439610, 1229558175) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_161_58_29 : statsWU 161 58 29 = (119700, 11304075, 4474265, 1252887075) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_169_58_29 : statsWU 169 58 29 = (126900, 12495675, 4751505, 1450134675) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_170_58_29 : statsWU 170 58 29 = (127800, 12648675, 4786160, 1476144675) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_174_58_29 : statsWU 174 58 29 = (131400, 13269675, 4924780, 1583271675) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_175_58_29 : statsWU 175 58 29 = (132300, 13427175, 4959435, 1610834175) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_176_58_29 : statsWU 176 58 29 = (133200, 13585575, 4994090, 1638712575) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_177_58_29 : statsWU 177 58 29 = (134100, 13744875, 5028745, 1666908675) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_178_58_29 : statsWU 178 58 29 = (135000, 13905075, 5063400, 1695424275) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_247_58_29 : statsWU 247 58 29 = (197100, 27132375, 7454595, 4537472175) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_248_58_29 : statsWU 248 58 29 = (198000, 27355575, 7489250, 4592825775) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_249_58_29 : statsWU 249 58 29 = (198900, 27579675, 7523905, 4648626675) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)
theorem groupStats_250_58_29 : statsWU 250 58 29 = (199800, 27804675, 7558560, 4704876675) :=
  statsWU_of_cached (by decide) baseStats_58_29 plateStats_58_29 (by decide +kernel)

def baseRank_59_32 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 929 1886 2871) (quad 4781 6744 8760 11694)) (n (quad 14703 17787 21779 25865) (quad 30045 35120 40305 45600))) (n (n (quad 51774 58071 64491 71771) (quad 79184 86730 95114 103638)) (n (quad 112302 121779 131400 141165) (quad 151715 162410 173250 184845)))) (n (n (n (quad 196584 208469 221078 233831) (quad 246730 260323 274059 287942)) (n (quad 302488 317177 332013 347482) (quad 363093 378852 395213 411716))) (n (n (quad 428367 445590 462954 480467) (quad 498521 516716 535060 553915)) (n (quad 572910 592055 611680 631445) (quad 651360 671725 692229 712884))))) (n (n (n (n (quad 733958 755171 776535 798288) (quad 820179 842222 864623 887162)) (n (quad 909853 932872 956028 979337) (quad 1002943 1026686 1050582 1074745))) (n (n (quad 1099044 1123497 1148186 1173011) (quad 1197990 1223175 1248495 1273970)) (n (quad 1299620 1325405 1351345 1377430) (quad 1403650 1429996 1456459 1483030)))) (n (n (n (quad 1509701 1536464 1563311 1590235) (quad 1617229 1644286 1671400 1698565)) (n (quad 1725775 1753025 1780310 1807625) (quad 1834966 1862329 1889710 1917106))) (n (n (quad 1944514 1971931 1999355 2026784) (quad 2054216 2081650 2109085 2136520)) (n (quad 2163955 2191390 2218825 2246260) (quad 2273695 2301130 2328565 2356000)))))) (quadraticTree 7 2383435 27435 0)) (quadraticTree 8 5895115 27435 0)) (quadraticTree 9 12918475 27435 0))
def tailRank_59_32 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17390)))) (n (n (n (quad 19566 21937 24514 27307) (quad 30326 33581 37083 40841)) (n (quad 44866 49168 53757 58643) (quad 63837 69348 75187 81364))) (n (n (quad 87889 94772 102024 109654) (quad 117673 126091 134918 144164)) (n (quad 153840 163955 174520 185545) (quad 197040 209015 221481 234447))))) (n (n (n (n (quad 247924 261922 276451 291521) (quad 307143 323326 340081 357418)) (n (quad 375347 393878 413022 432788) (quad 453187 474229 495924 518282))) (n (n (quad 541314 565029 589438 614551) (quad 640378 666929 694215 722245)) (n (quad 751030 780580 810905 842015) (quad 873920 906629 940151 974495)))) (n (n (n (quad 1009669 1045681 1082539 1120250) (quad 1158821 1198259 1238570 1279760)) (n (quad 1321835 1364800 1408660 1453420) (quad 1499084 1545656 1593140 1641539))) (n (n (quad 1690856 1741094 1792255 1844341) (quad 1897354 1951295 2006165 2061965)) (n (quad 2118695 2176355 2234945 2294465) (quad 2354915 2416295 2478605 2541845)))))) (quadraticTree 7 2606015 65100 930)) (quadraticTree 8 18497855 184140 930)) (quadraticTree 9 95992895 422220 930))
theorem rank_eq_59_32 : buildWUTables 59 32 = (baseRank_59_32, tailRank_59_32) := by
  decide +kernel
private theorem baseStats_59_32 : tailBase 59 32 = (27435, 1128245, 930465, 50321525) := by decide +kernel
private theorem plateStats_59_32 : tailPlate 59 32 = (930, 36425) := by decide +kernel
theorem groupStats_189_59_32 : statsWU 189 59 32 = (149265, 16235165, 5702140, 2097796505) :=
  statsWU_of_cached (by decide) baseStats_59_32 plateStats_59_32 (by decide +kernel)
theorem groupStats_190_59_32 : statsWU 190 59 32 = (150195, 16411865, 5738565, 2131369505) :=
  statsWU_of_cached (by decide) baseStats_59_32 plateStats_59_32 (by decide +kernel)
theorem groupStats_191_59_32 : statsWU 191 59 32 = (151125, 16589495, 5774990, 2165296835) :=
  statsWU_of_cached (by decide) baseStats_59_32 plateStats_59_32 (by decide +kernel)
theorem groupStats_192_59_32 : statsWU 192 59 32 = (152055, 16768055, 5811415, 2199580355) :=
  statsWU_of_cached (by decide) baseStats_59_32 plateStats_59_32 (by decide +kernel)
theorem groupStats_193_59_32 : statsWU 193 59 32 = (152985, 16947545, 5847840, 2234221925) :=
  statsWU_of_cached (by decide) baseStats_59_32 plateStats_59_32 (by decide +kernel)
theorem groupStats_239_59_32 : statsWU 239 59 32 = (195765, 26209415, 7523390, 4246956755) :=
  statsWU_of_cached (by decide) baseStats_59_32 plateStats_59_32 (by decide +kernel)
theorem groupStats_240_59_32 : statsWU 240 59 32 = (196695, 26432615, 7559815, 4300524755) :=
  statsWU_of_cached (by decide) baseStats_59_32 plateStats_59_32 (by decide +kernel)
theorem groupStats_241_59_32 : statsWU 241 59 32 = (197625, 26656745, 7596240, 4354540085) :=
  statsWU_of_cached (by decide) baseStats_59_32 plateStats_59_32 (by decide +kernel)
theorem groupStats_242_59_32 : statsWU 242 59 32 = (198555, 26881805, 7632665, 4409004605) :=
  statsWU_of_cached (by decide) baseStats_59_32 plateStats_59_32 (by decide +kernel)
theorem groupStats_243_59_32 : statsWU 243 59 32 = (199485, 27107795, 7669090, 4463920175) :=
  statsWU_of_cached (by decide) baseStats_59_32 plateStats_59_32 (by decide +kernel)
theorem groupStats_244_59_32 : statsWU 244 59 32 = (200415, 27334715, 7705515, 4519288655) :=
  statsWU_of_cached (by decide) baseStats_59_32 plateStats_59_32 (by decide +kernel)
theorem groupStats_247_59_32 : statsWU 247 59 32 = (203205, 28021055, 7814790, 4688130155) :=
  statsWU_of_cached (by decide) baseStats_59_32 plateStats_59_32 (by decide +kernel)

def baseRank_76_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1504 3041 4618) (quad 7688 10828 14039 18735)) (n (quad 23530 28429 34798 41296) (quad 47925 56009 64247 72642))) (n (n (quad 82473 92481 102669 114271) (quad 126070 138069 151457 165059)) (n (quad 178878 194058 209466 225105) (quad 242074 259282 276732 295478)))) (n (n (n (quad 314471 333714 354216 374970) (quad 395980 418210 440697 463444)) (n (quad 487373 511561 536015 561609) (quad 587467 613592 640819 668309))) (n (n (quad 696072 724892 753980 783339) (quad 813717 844360 875280 907173)) (n (quad 939336 971774 1005147 1038787) (quad 1072708 1107518 1142600 1177961))))) (n (n (n (n (quad 1214173 1250654 1287420 1324991) (quad 1362836 1400964 1439859 1479025)) (n (quad 1518480 1558656 1599108 1639847) (quad 1681269 1722964 1764952 1807577))) (n (n (quad 1850480 1893674 1937467 1981535) (quad 2025900 2070818 2116016 2161509)) (n (quad 2207517 2253802 2300388 2347443) (quad 2394780 2442416 2490483 2538829)))) (n (n (n (quad 2587480 2636516 2685836 2735459) (quad 2785429 2835680 2886240 2937101)) (n (quad 2988248 3039702 3091419 3143420) (quad 3195691 3248223 3301002 3354050))) (n (n (quad 3407322 3460840 3514591 3568565) (quad 3622749 3677166 3731770 3786584)) (n (quad 3841596 3896795 3952170 4007710) (quad 4063405 4119245 4175220 4231321)))))) (n (n (n (n (n (quad 4287539 4343865 4400291 4456809) (quad 4513411 4570090 4626839 4683651)) (n (quad 4740520 4797440 4854405 4911410) (quad 4968450 5025520 5082616 5139734))) (n (n (quad 5196870 5254021 5311184 5368356) (quad 5425535 5482719 5539906 5597095)) (n (quad 5654285 5711475 5768665 5825855) (quad 5883045 5940235 5997425 6054615)))) (quadraticTree 5 6111805 57190 0)) (quadraticTree 6 7941885 57190 0))) (quadraticTree 8 11602045 57190 0)) (quadraticTree 9 26242685 57190 0))
def tailRank_76_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30380 33667 37211 41025)) (n (quad 45120 49510 54205 59220) (quad 64565 70255 76300 82716))) (n (n (quad 89512 96705 104304 112326) (quad 120780 129683 139044 148880)) (n (quad 159200 170021 181352 193210) (quad 205604 218551 232060 246148))))) (n (n (n (n (quad 260824 276105 292000 308526) (quad 325692 343515 362004 381176)) (n (quad 401040 421613 442904 464930) (quad 487700 511231 535532 560620))) (n (n (quad 586504 613201 640720 669078) (quad 698284 728355 759300 791136)) (n (quad 823872 857525 892104 927626) (quad 964100 1001543 1039964 1079380)))) (n (n (n (quad 1119800 1161241 1203712 1247230) (quad 1291804 1337451 1384180 1432008)) (n (quad 1480944 1531005 1582200 1634545) (quad 1688050 1742730 1798595 1855660))) (n (n (quad 1913935 1973434 2034168 2096150) (quad 2159391 2223904 2289700 2356791)) (n (quad 2425189 2494905 2565950 2638335) (quad 2712070 2787165 2863630 2941474)))))) (n (n (n (n (n (quad 3020706 3101335 3183369 3266816) (quad 3351684 3437980 3525711 3614884)) (n (quad 3705505 3797580 3891115 3986115) (quad 4082585 4180530 4279954 4380861))) (n (n (quad 4483255 4587139 4692516 4799389) (quad 4907760 5017631 5129004 5241880)) (n (quad 5356260 5472145 5589535 5708430) (quad 5828830 5950735 6074145 6199060)))) (quadraticTree 5 6325480 127925 1505)) (quadraticTree 6 11165560 176085 1505))) (quadraticTree 8 25469080 272405 1505)) (quadraticTree 9 144327960 657685 1505))
theorem rank_eq_76_34 : buildWUTables 76 34 = (baseRank_76_34, tailRank_76_34) := by
  decide +kernel
private theorem baseStats_76_34 : tailBase 76 34 = (57190, 3038595, 2488850, 174993875) := by decide +kernel
private theorem plateStats_76_34 : tailPlate 76 34 = (1505, 75635) := by decide +kernel
theorem groupStats_198_76_34 : statsWU 198 76 34 = (242305, 28399350, 11791955, 3882785620) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_201_76_34 : statsWU 201 76 34 = (246820, 29302350, 12018860, 4063388630) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_202_76_34 : statsWU 202 76 34 = (248325, 29606360, 12094495, 4124798650) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_208_76_34 : statsWU 208 76 34 = (257355, 31462025, 12548305, 4506164145) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_209_76_34 : statsWU 209 76 34 = (258860, 31776570, 12623940, 4571904050) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_243_76_34 : statsWU 243 76 34 = (310030, 43366575, 15195530, 7201965295) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_244_76_34 : statsWU 244 76 34 = (311535, 43733795, 15271165, 7291566975) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_245_76_34 : statsWU 245 76 34 = (313040, 44102520, 15346800, 7381904600) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_246_76_34 : statsWU 246 76 34 = (314545, 44472750, 15422435, 7472981180) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_247_76_34 : statsWU 247 76 34 = (316050, 44844485, 15498070, 7564799725) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_248_76_34 : statsWU 248 76 34 = (317555, 45217725, 15573705, 7657363245) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_249_76_34 : statsWU 249 76 34 = (319060, 45592470, 15649340, 7750674750) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_250_76_34 : statsWU 250 76 34 = (320565, 45968720, 15724975, 7844737250) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_251_76_34 : statsWU 251 76 34 = (322070, 46346475, 15800610, 7939553755) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_252_76_34 : statsWU 252 76 34 = (323575, 46725735, 15876245, 8035127275) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_253_76_34 : statsWU 253 76 34 = (325080, 47106500, 15951880, 8131460820) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_254_76_34 : statsWU 254 76 34 = (326585, 47488770, 16027515, 8228557400) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_255_76_34 : statsWU 255 76 34 = (328090, 47872545, 16103150, 8326420025) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)

def baseRank_77_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1557 3150 4781) (quad 7963 11216 14541 19409)) (n (quad 24380 29454 36060 42798) (quad 49667 58054 66599 75300))) (n (n (quad 85502 95885 106446 118488) (quad 130731 143171 157069 171185)) (n (quad 185514 201275 217268 233487) (quad 251109 268974 287075 306547)))) (n (n (n (quad 326270 346236 367538 389096) (quad 410901 434004 457365 480975)) (n (quad 505843 530971 556348 582944) (quad 609799 636905 665188 693732))) (n (n (quad 722526 752458 782650 813094) (quad 844634 876436 908489 941599)) (n (quad 974970 1008594 1043233 1078135) (quad 1113289 1149419 1185811 1222457))))) (n (n (n (n (quad 1260037 1297881 1335978 1374970) (quad 1414225 1453735 1494098 1534726)) (n (quad 1575608 1617304 1659264 1701480) (quad 1744468 1787722 1831231 1875473))) (n (n (quad 1919980 1964744 2010199 2055921) (quad 2101899 2148529 2195425 2242579)) (n (quad 2290343 2338375 2386664 2435524) (quad 2484651 2534037 2583952 2634136)))) (n (n (n (quad 2684578 2735510 2786710 2838170) (quad 2890078 2942256 2994693 3047539)) (n (quad 3100654 3154030 3207773 3261787) (quad 3316061 3370663 3425535 3480669))) (n (n (quad 3536089 3591781 3647734 3703934) (quad 3760406 3817100 3874041 3931216)) (n (quad 3988613 4046220 4104025 4162017) (quad 4220185 4278518 4337006 4395639)))))) (n (n (n (n (n (quad 4454407 4513301 4572312 4631431) (quad 4690650 4749961 4809356 4868828)) (n (quad 4928370 4987975 5047637 5107350) (quad 5167108 5226906 5286739 5346602))) (n (n (quad 5406491 5466402 5526331 5586275) (quad 5646231 5706196 5766168 5826145)) (n (quad 5886125 5946107 6006090 6066073) (quad 6126056 6186039 6246022 6306005)))) (quadraticTree 5 6365988 59983 0)) (quadraticTree 6 8285444 59983 0))) (quadraticTree 8 12124356 59983 0)) (quadraticTree 9 27480004 59983 0))
def tailRank_77_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41040)) (n (quad 45147 49552 54269 59310) (quad 64690 70420 76515 82987))) (n (n (quad 89850 97116 104800 112913) (quad 121470 130483 139966 149931)) (n (quad 160393 171363 182856 194884) (quad 207461 220599 234313 248614))))) (n (n (n (n (quad 263517 279034 295179 311964) (quad 329404 347510 366297 385777)) (n (quad 405964 426870 448510 470895) (quad 494040 517957 542660 568161))) (n (n (quad 594475 621613 649590 678418) (quad 708111 738681 770143 802508)) (n (quad 835791 870004 905161 941274) (quad 978358 1016424 1055487 1095559)))) (n (n (n (quad 1136654 1178784 1221964 1266205) (quad 1311522 1357927 1405434 1454055)) (n (quad 1503805 1554695 1606740 1659952) (quad 1714345 1769931 1826725 1884738))) (n (n (quad 1943985 2004478 2066231 2129256) (quad 2193567 2259176 2326096 2394340)) (n (quad 2463920 2534848 2607136 2680795) (quad 2755836 2832270 2910107 2989357)))))) (n (n (n (n (n (quad 3070030 3152135 3235681 3320677) (quad 3407131 3495051 3584445 3675320)) (n (quad 3767683 3861541 3956900 4053766) (quad 4152145 4252042 4353462 4456410))) (n (n (quad 4560890 4666906 4774462 4883561) (quad 4994206 5106400 5220145 5335443)) (n (quad 5452296 5570705 5690671 5812195) (quad 5935277 6059917 6186115 6313871)))) (quadraticTree 5 6443185 130872 1558)) (quadraticTree 6 11403857 180728 1558))) (quadraticTree 8 26111377 280440 1558)) (quadraticTree 9 148757137 679288 1558))
theorem rank_eq_77_37 : buildWUTables 77 37 = (baseRank_77_37, tailRank_77_37) := by
  decide +kernel
private theorem baseStats_77_37 : tailBase 77 37 = (59983, 3231292, 2661710, 188594342) := by decide +kernel
private theorem plateStats_77_37 : tailPlate 77 37 = (1558, 79667) := by decide +kernel
theorem groupStats_200_77_37 : statsWU 200 77 37 = (253175, 29988384, 12540418, 4141978834) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_201_77_37 : statsWU 201 77 37 = (254733, 30301542, 12620085, 4204923592) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_202_77_37 : statsWU 202 77 37 = (256291, 30616258, 12699752, 4268496224) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_204_77_37 : statsWU 204 77 37 = (259407, 31250364, 12859086, 4397537574) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_205_77_37 : statsWU 205 77 37 = (260965, 31569754, 12938753, 4463012524) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_206_77_37 : statsWU 206 77 37 = (262523, 31890702, 13018420, 4529127812) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_207_77_37 : statsWU 207 77 37 = (264081, 32213208, 13098087, 4595886554) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_208_77_37 : statsWU 208 77 37 = (265639, 32537272, 13177754, 4663291866) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_212_77_37 : statsWU 212 77 37 = (271871, 33849108, 13496422, 4939441134) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_242_77_37 : statsWU 242 77 37 = (318611, 44482458, 15886432, 7362029864) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_244_77_37 : statsWU 244 77 37 = (321727, 45241204, 16045766, 7546785294) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_246_77_37 : statsWU 246 77 37 = (324843, 46006182, 16205100, 7734588172) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_257_77_37 : statsWU 257 77 37 = (341981, 50324958, 17081437, 8823091104) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_282_77_37 : statsWU 282 77 37 = (380931, 60841458, 19073112, 11664571504) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_283_77_37 : statsWU 283 77 37 = (382489, 61282372, 19152779, 11789350166) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_284_77_37 : statsWU 284 77 37 = (384047, 61724844, 19232446, 11915012214) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_289_77_37 : statsWU 289 77 37 = (391837, 63960574, 19630781, 12556682304) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_290_77_37 : statsWU 290 77 37 = (393395, 64412394, 19710448, 12687710104) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)

def baseRank_78_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1599 3236 4910) (quad 8179 11521 14934 19935)) (n (quad 25041 30249 37035 43955) (quad 51005 59620 68395 77325))) (n (n (quad 87804 98466 109305 121674) (quad 134246 147014 161290 175786)) (n (quad 190494 206685 223110 239760) (quad 257865 276215 294800 314809)))) (n (n (n (quad 335071 355575 377469 399621) (quad 422019 445770 469781 494039)) (n (quad 519610 545441 571519 598870) (quad 626481 654339 683430 712781))) (n (n (quad 742379 773170 804221 835519) (quad 867970 900681 933639 967710)) (n (quad 1002041 1036619 1072270 1108181) (quad 1144339 1181530 1218981 1256679))))) (n (n (n (n (quad 1295370 1334321 1373519 1413670) (quad 1454081 1494739 1536310 1578141)) (n (quad 1620219 1663170 1706381 1749839) (quad 1794130 1838681 1883479 1929070))) (n (n (quad 1974921 2021019 2067870 2114981) (quad 2162339 2210410 2258741 2307319)) (n (quad 2356570 2406081 2455839 2506230) (quad 2556881 2607779 2659270 2711021)))) (n (n (n (quad 2763019 2815570 2868381 2921439) (quad 2975010 3028841 3082919 3137470)) (n (quad 3192281 3247339 3302830 3358581) (quad 3414579 3470970 3527621 3584519))) (n (n (quad 3641770 3699281 3757039 3815110) (quad 3873441 3932019 3990870 4049981)) (n (quad 4109339 4168931 4228745 4288769) (quad 4348991 4409400 4469985 4530735)))))) (n (n (n (n (n (quad 4591640 4652690 4713875 4775186) (quad 4836614 4898150 4959786 5021514)) (n (quad 5083326 5145215 5207174 5269196) (quad 5331275 5393405 5455580 5517795))) (n (n (quad 5580045 5642325 5704631 5766959) (quad 5829305 5891666 5954039 6016421)) (n (quad 6078810 6141204 6203601 6266000) (quad 6328400 6390800 6453200 6515600)))) (quadraticTree 5 6578000 62400 0)) (quadraticTree 6 8574800 62400 0))) (quadraticTree 8 12568400 62400 0)) (quadraticTree 9 28542800 62400 0))
def tailRank_78_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49559 54281 59330) (quad 64719 70461 76570 83059))) (n (n (quad 89941 97230 104939 113081) (quad 121670 130719 140241 150250)) (n (quad 160759 171781 183330 195419) (quad 208061 221270 235059 249441))))) (n (n (n (n (quad 264430 280039 296281 313170) (quad 330719 348941 367850 387459)) (n (quad 407781 428830 450619 473161) (quad 496470 520559 545441 571130))) (n (n (quad 597639 624981 653170 682219) (quad 712141 742950 774659 807281)) (n (quad 840830 875319 910761 947170) (quad 984559 1022941 1062330 1102739)))) (n (n (n (quad 1144181 1186670 1230219 1274841) (quad 1320550 1367359 1415281 1464330)) (n (quad 1514519 1565861 1618370 1672059) (quad 1726941 1783030 1840339 1898881))) (n (n (quad 1958670 2019719 2082041 2145650) (quad 2210559 2276781 2344330 2413219)) (n (quad 2483461 2555069 2628055 2702431) (quad 2778209 2855400 2934015 3014065)))))) (n (n (n (n (n (quad 3095560 3178510 3262925 3348814) (quad 3436186 3525050 3615414 3707286)) (n (quad 3800674 3895585 3992026 4090004) (quad 4189525 4290595 4393220 4497405))) (n (n (quad 4603155 4710475 4819369 4929841) (quad 5041895 5155534 5270761 5387579)) (n (quad 5505990 5625996 5747599 5870800) (quad 5995600 6122000 6250000 6379600)))) (quadraticTree 5 6510800 132800 1600)) (quadraticTree 6 11554000 184000 1600))) (quadraticTree 8 26555600 286400 1600)) (quadraticTree 9 152098000 696000 1600))
theorem rank_eq_78_40 : buildWUTables 78 40 = (baseRank_78_40, tailRank_78_40) := by
  decide +kernel
private theorem baseStats_78_40 : tailBase 78 40 = (62400, 3406000, 2808260, 201401200) := by decide +kernel
private theorem plateStats_78_40 : tailPlate 78 40 = (1600, 82940) := by decide +kernel
theorem groupStats_243_78_40 : statsWU 243 78 40 = (328000, 46034800, 16576300, 7653207600) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_244_78_40 : statsWU 244 78 40 = (329600, 46425200, 16659240, 7748465200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_245_78_40 : statsWU 245 78 40 = (331200, 46817200, 16742180, 7844505200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_246_78_40 : statsWU 246 78 40 = (332800, 47210800, 16825120, 7941330800) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_247_78_40 : statsWU 247 78 40 = (334400, 47606000, 16908060, 8038945200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_248_78_40 : statsWU 248 78 40 = (336000, 48002800, 16991000, 8137351600) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_249_78_40 : statsWU 249 78 40 = (337600, 48401200, 17073940, 8236553200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_250_78_40 : statsWU 250 78 40 = (339200, 48801200, 17156880, 8336553200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_251_78_40 : statsWU 251 78 40 = (340800, 49202800, 17239820, 8437354800) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_252_78_40 : statsWU 252 78 40 = (342400, 49606000, 17322760, 8538961200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_253_78_40 : statsWU 253 78 40 = (344000, 50010800, 17405700, 8641375600) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_254_78_40 : statsWU 254 78 40 = (345600, 50417200, 17488640, 8744601200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_255_78_40 : statsWU 255 78 40 = (347200, 50825200, 17571580, 8848641200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_256_78_40 : statsWU 256 78 40 = (348800, 51234800, 17654520, 8953498800) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_257_78_40 : statsWU 257 78 40 = (350400, 51646000, 17737460, 9059177200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_258_78_40 : statsWU 258 78 40 = (352000, 52058800, 17820400, 9165679600) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_259_78_40 : statsWU 259 78 40 = (353600, 52473200, 17903340, 9273009200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_260_78_40 : statsWU 260 78 40 = (355200, 52889200, 17986280, 9381169200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_261_78_40 : statsWU 261 78 40 = (356800, 53306800, 18069220, 9490162800) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_265_78_40 : statsWU 265 78 40 = (363200, 54993200, 18400980, 9934537200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_267_78_40 : statsWU 267 78 40 = (366400, 55846000, 18566860, 10161809200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_268_78_40 : statsWU 268 78 40 = (368000, 56274800, 18649800, 10276727600) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_269_78_40 : statsWU 269 78 40 = (369600, 56705200, 18732740, 10392505200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_270_78_40 : statsWU 270 78 40 = (371200, 57137200, 18815680, 10509145200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_271_78_40 : statsWU 271 78 40 = (372800, 57570800, 18898620, 10626650800) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_272_78_40 : statsWU 272 78 40 = (374400, 58006000, 18981560, 10745025200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_273_78_40 : statsWU 273 78 40 = (376000, 58442800, 19064500, 10864271600) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_274_78_40 : statsWU 274 78 40 = (377600, 58881200, 19147440, 10984393200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_275_78_40 : statsWU 275 78 40 = (379200, 59321200, 19230380, 11105393200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_276_78_40 : statsWU 276 78 40 = (380800, 59762800, 19313320, 11227274800) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_277_78_40 : statsWU 277 78 40 = (382400, 60206000, 19396260, 11350041200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_278_78_40 : statsWU 278 78 40 = (384000, 60650800, 19479200, 11473695600) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_279_78_40 : statsWU 279 78 40 = (385600, 61097200, 19562140, 11598241200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_280_78_40 : statsWU 280 78 40 = (387200, 61545200, 19645080, 11723681200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_281_78_40 : statsWU 281 78 40 = (388800, 61994800, 19728020, 11850018800) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_282_78_40 : statsWU 282 78 40 = (390400, 62446000, 19810960, 11977257200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_283_78_40 : statsWU 283 78 40 = (392000, 62898800, 19893900, 12105399600) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_284_78_40 : statsWU 284 78 40 = (393600, 63353200, 19976840, 12234449200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_285_78_40 : statsWU 285 78 40 = (395200, 63809200, 20059780, 12364409200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_286_78_40 : statsWU 286 78 40 = (396800, 64266800, 20142720, 12495282800) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_287_78_40 : statsWU 287 78 40 = (398400, 64726000, 20225660, 12627073200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)

def baseRank_96_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2391 4826 7310) (quad 12176 17132 22179 29600)) (n (quad 37151 44835 54880 65094) (quad 75479 88210 101146 114288))) (n (n (quad 129758 145466 161412 179665) (quad 198186 216974 238045 259411)) (n (quad 281070 304985 329219 353769) (quad 380545 407661 435113 464758)))) (n (n (n (quad 494761 525117 557630 590516) (quad 623769 659140 694896 731030)) (n (quad 769240 807844 846834 887855) (quad 929276 971088 1014883 1059082))) (n (n (quad 1103675 1150203 1197137 1244469) (quad 1293685 1343311 1393335 1445195)) (n (quad 1497464 1550135 1604588 1659454) (quad 1714720 1771720 1829131 1886946))))) (n (n (n (n (quad 1946441 2006351 2066663 2128607) (quad 2190964 2253727 2318068 2382826)) (n (quad 2447988 2514680 2581787 2649302) (quad 2718293 2787703 2857519 2928763))) (n (n (quad 3000424 3072495 3145940 3219806) (quad 3294080 3369680 3445699 3522130)) (n (quad 3599833 3677959 3756495 3836255) (quad 3916436 3997031 4078796 4160986)))) (n (n (n (quad 4243588 4327312 4411459 4496022) (quad 4581653 4667711 4754183 4841675)) (n (quad 4929592 5017927 5107228 5196958) (quad 5287104 5378168 5469659 5561570))) (n (n (quad 5654345 5747551 5841175 5935615) (quad 6030484 6125775 6221828 6318314)) (n (quad 6415220 6512840 6610891 6709366) (quad 6808501 6908071 7008063 7108667)))))) (n (n (n (n (n (quad 7209704 7311167 7413188 7515646) (quad 7618528 7721920 7825747 7930002)) (n (quad 8034713 8139863 8245439 8351423) (quad 8457845 8564645 8671852 8779450))) (n (n (quad 8887425 8995760 9104486 9213542) (quad 9322958 9432719 9542810 9653216)) (n (quad 9763923 9874917 9986184 10097711) (quad 10209485 10321493 10433723 10546163)))) (n (n (n (quad 10658801 10771626 10884627 10997793) (quad 11111114 11224580 11338181 11451908)) (n (quad 11565752 11679704 11793756 11907900) (quad 12022128 12136433 12250808 12365246))) (n (n (quad 12479741 12594287 12708878 12823509) (quad 12938175 13052871 13167593 13282337)) (n (quad 13397099 13511876 13626665 13741463) (quad 13856268 13971078 14085891 14200706))))) (quadraticTree 6 14315522 114816 0))) (quadraticTree 8 21663746 114816 0)) (quadraticTree 9 51056642 114816 0))
def tailRank_96_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83163))) (n (n (quad 90097 97453 105248 113496) (quad 122215 131419 141126 151350)) (n (quad 162110 173419 185297 197757) (quad 210818 224494 238804 253761))))) (n (n (n (n (quad 269385 285689 302692 320408) (quad 338856 358049 378007 398743)) (n (quad 420276 442620 465794 489811) (quad 514691 540447 567098 594658))) (n (n (quad 623146 652575 682965 714329) (quad 746686 780050 814440 849869)) (n (quad 886357 923917 962568 1002324) (quad 1043204 1085221 1128395 1172739)))) (n (n (n (quad 1218272 1265008 1312966 1362159) (quad 1412607 1464323 1517326 1571630)) (n (quad 1627254 1684211 1742521 1802197) (quad 1863258 1925718 1989596 2054905))) (n (n (quad 2121665 2189889 2259596 2330800) (quad 2403520 2477769 2553567 2630927)) (n (quad 2709868 2790404 2872554 2956331) (quad 3041755 3128839 3217602 3308058)))))) (n (n (n (n (n (quad 3400226 3494119 3589757 3687153) (quad 3786326 3887290 3990064 4094661)) (n (quad 4201101 4309397 4419568 4531628) (quad 4645595 4761483 4879310 4999090))) (n (n (quad 5120840 5244575 5370311 5498063) (quad 5627847 5759678 5893571 6029541)) (n (quad 6167602 6307768 6450053 6594470) (quad 6741032 6889752 7040642 7193714)))) (n (n (n (quad 7348980 7506451 7666138 7828052) (quad 7992203 8158601 8327256 8498177)) (n (quad 8671373 8846853 9024625 9204697) (quad 9387077 9571772 9758789 9948135))) (n (n (quad 10139816 10333838 10530207 10728928) (quad 10930006 11133446 11339252 11547428)) (n (quad 11757978 11970905 12186212 12403902) (quad 12623977 12846439 13071290 13298531))))) (quadraticTree 6 13528163 232024 2392))) (quadraticTree 8 33199971 385112 2392)) (quadraticTree 9 209863523 997464 2392))
theorem rank_eq_96_45 : buildWUTables 96 45 = (baseRank_96_45, tailRank_96_45) := by
  decide +kernel
private theorem baseStats_96_45 : tailBase 96 45 = (114816, 7729150, 6355820, 563384770) := by decide +kernel
private theorem plateStats_96_45 : tailPlate 96 45 = (2392, 152421) := by decide +kernel
theorem groupStats_253_96_45 : statsWU 253 96 45 = (492752, 73678982, 30438338, 12857831818) :=
  statsWU_of_cached (by decide) baseStats_96_45 plateStats_96_45 (by decide +kernel)
theorem groupStats_285_96_45 : statsWU 285 96 45 = (569296, 94307590, 35315810, 18423767050) :=
  statsWU_of_cached (by decide) baseStats_96_45 plateStats_96_45 (by decide +kernel)
theorem groupStats_286_96_45 : statsWU 286 96 45 = (571688, 94991702, 35468231, 18619423082) :=
  statsWU_of_cached (by decide) baseStats_96_45 plateStats_96_45 (by decide +kernel)
theorem groupStats_290_96_45 : statsWU 290 96 45 = (581256, 97752070, 36077915, 19415801210) :=
  statsWU_of_cached (by decide) baseStats_96_45 plateStats_96_45 (by decide +kernel)

def baseRank_97_48 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2449 4945 7488) (quad 12476 17555 22725 30333)) (n (quad 38073 45945 56245 66715) (quad 77355 90410 103670 117135))) (n (n (quad 132999 149100 165438 184156) (quad 203140 222390 243998 265898)) (n (quad 288090 312615 337455 362610) (quad 390070 417865 445995 476399)))) (n (n (n (quad 507155 538263 571611 605325) (quad 639405 675688 712348 749385)) (n (quad 788585 828170 868140 910230) (quad 952710 995580 1040524 1085860))) (n (n (quad 1131588 1179341 1227486 1276023) (quad 1326536 1377440 1428737 1481960)) (n (quad 1535574 1589581 1645465 1701739) (quad 1758407 1816902 1875787 1935066))))) (n (n (n (n (quad 1996123 2057569 2119410 2182979) (quad 2246937 2311290 2377322 2443742)) (n (quad 2510558 2579003 2647836 2717065) (quad 2787874 2859070 2930663 3003786))) (n (n (quad 3077296 3151203 3226591 3302365) (quad 3378537 3456140 3534129 3612516)) (n (quad 3692285 3772439 3852992 3934877) (quad 4017147 4099816 4183768 4268104)))) (n (n (n (quad 4352840 4438809 4525162 4611915) (quad 4699852 4788172 4876893 4966748)) (n (quad 5056986 5147625 5239349 5331455) (quad 5423963 5517506 5611431 5705758))) (n (n (quad 5801071 5896765 5992862 6089895) (quad 6187309 6285126 6383830 6482914)) (n (quad 6582402 6682727 6783432 6884541) (quad 6986438 7088714 7191395 7294814)))))) (n (n (n (n (n (quad 7398612 7502815 7607707 7712977) (quad 7818653 7924968 8031661 8138760)) (n (quad 8246449 8354515 8462988 8572001) (quad 8681391 8791188 8901476 9012140))) (n (n (quad 9123212 9234725 9346614 9458911) (quad 9571600 9684665 9798090 9911860)) (n (quad 10025960 10140375 10255091 10370094) (quad 10485370 10600906 10716689 10832706)))) (n (n (n (quad 10948945 11065394 11182041 11298875) (quad 11415885 11533060 11650390 11767865)) (n (quad 11885475 12003211 12121064 12239025) (quad 12357086 12475239 12593476 12711790))) (n (n (quad 12830174 12948621 13067125 13185680) (quad 13304280 13422920 13541595 13660300)) (n (quad 13779031 13897784 14016555 14135341) (quad 14254139 14372946 14491760 14610579))))) (n (n (n (n (quad 14729401 14848225 14967050 15085875) (quad 15204700 15323525 15442350 15561175)) (n (quad 15680000 15798825 15917650 16036475) (quad 16155300 16274125 16392950 16511775))) (quadraticTree 4 16630600 118825 0)) (quadraticTree 5 18531800 118825 0)))) (quadraticTree 8 22334200 118825 0)) (quadraticTree 9 52753400 118825 0))
def tailRank_97_48 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105263 113523) (quad 122257 131482 141214 151470)) (n (quad 162266 173619 185545 198061) (quad 211183 224928 239312 254352))))) (n (n (n (n (quad 270064 286465 303571 321399) (quad 339965 359286 379378 400258)) (n (quad 421942 444447 467789 491985) (quad 517051 543004 569860 597636))) (n (n (quad 626348 656013 686647 718267) (quad 750889 784530 819206 854934)) (n (quad 891730 929611 968593 1008693) (quad 1049927 1092312 1135864 1180600)))) (n (n (n (quad 1226536 1273689 1322075 1371711) (quad 1422613 1474798 1528282 1583082)) (n (quad 1639214 1696695 1755541 1815769) (quad 1877395 1940436 2004908 2070828))) (n (n (quad 2138212 2207077 2277439 2349315) (quad 2422721 2497674 2574190 2652286)) (n (quad 2731978 2813283 2896217 2980797) (quad 3067039 3154960 3244576 3335904)))))) (n (n (n (n (n (quad 3428960 3523761 3620323 3718663) (quad 3818797 3920742 4024514 4130130)) (n (quad 4237606 4346959 4458205 4571361) (quad 4686443 4803468 4922452 5043412))) (n (n (quad 5166364 5291325 5418311 5547339) (quad 5678425 5811585 5946835 6084190)) (n (quad 6223665 6365275 6509034 6654956) (quad 6803055 6953344 7105836 7260544)))) (n (n (n (quad 7417480 7576656 7738084 7901775) (quad 8067740 8235990 8406535 8579385)) (n (quad 8754550 8932039 9111861 9294025) (quad 9478539 9665411 9854649 10046260))) (n (n (quad 10240251 10436629 10635400 10836570) (quad 11040145 11246130 11454530 11665350)) (n (quad 11878594 12094266 12312370 12532909) (quad 12755886 12981304 13209165 13439471))))) (n (n (n (n (quad 13672224 13907425 14145075 14385175) (quad 14627725 14872725 15120175 15370075)) (n (quad 15622425 15877225 16134475 16394175) (quad 16656325 16920925 17187975 17457475))) (quadraticTree 4 17729425 274400 2450)) (quadraticTree 5 22413825 313600 2450)))) (quadraticTree 8 33664225 392000 2450)) (quadraticTree 9 213984225 1019200 2450))
theorem rank_eq_97_48 : buildWUTables 97 48 = (baseRank_97_48, tailRank_97_48) := by
  decide +kernel
private theorem baseStats_97_48 : tailBase 97 48 = (118825, 8085000, 6664000, 595546000) := by decide +kernel
private theorem plateStats_97_48 : tailPlate 97 48 = (2450, 158025) := by decide +kernel
theorem groupStats_315_97_48 : statsWU 315 97 48 = (655375, 118614300, 41271475, 25508993300) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)

def baseRank_116_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3476 7007 10596) (quad 17654 24822 32101 42841)) (n (quad 53742 64805 79318 94040) (quad 108972 127340 145962 164839))) (n (n (quad 187135 209727 232616 258904) (quad 285527 312486 342821 373527)) (n (quad 404605 439033 473865 509102) (quad 547660 586652 626079 668795)))) (n (n (n (quad 711972 755611 802504 849882) (quad 897746 948826 1000412 1052505)) (n (quad 1107773 1163565 1219882 1279330) (quad 1339317 1399844 1463455 1527617))) (n (n (quad 1592331 1660079 1728387 1797256) (quad 1869106 1941522 2014505 2090413)) (n (quad 2166890 2243937 2323851 2404335) (quad 2485392 2569256 2653692 2738701))))) (n (n (n (n (quad 2826459 2914787 3003691 3095282) (quad 3187445 3280183 3375550 3471487)) (n (quad 3568002 3667084 3766738 3866969) (quad 3969709 4073019 4176909 4283246))) (n (n (quad 4390155 4497643 4607520 4717967) (quad 4828996 4942352 5056280 5170789)) (n (quad 5287567 5404915 5522847 5642986) (quad 5763697 5884991 6008434 6132447)))) (n (n (n (quad 6257046 6383732 6510990 6638833) (quad 6768705 6899147 7030177 7163174)) (n (quad 7296743 7430899 7566964 7703599) (quad 7840824 7979896 8119540 8259773))) (n (n (quad 8401795 8544387 8687571 8832482) (quad 8977965 9124039 9271782 9420095)) (n (quad 9569002 9719516 9870602 10022281) (quad 10175509 10329307 10483701 10639582)))))) (n (n (n (n (n (quad 10796035 10953083 11111560 11270607) (quad 11430252 11591264 11752848 11915029)) (n (quad 12078519 12242579 12407239 12573146) (quad 12739625 12906703 13074970 13243807))) (n (n (quad 13413246 13583812 13754950 13926689) (quad 14099497 14272875 14446857 14621846)) (n (quad 14797407 14973571 15150684 15328367) (quad 15506656 15685832 15865580 16045933)))) (n (n (n (quad 16227115 16408867 16591227 16774354) (quad 16958053 17142359 17327374 17512959)) (n (quad 17699154 17885996 18073410 18261433) (quad 18450045 18639228 18828962 19019285))) (n (n (quad 19210121 19401508 19593427 19785859) (quad 19978786 20172190 20366053 20560358)) (n (quad 20755088 20950226 21145756 21341662) (quad 21537928 21734539 21931480 22128736))))) (n (n (n (n (quad 22326293 22524137 22722254 22920631) (quad 23119255 23318113 23517193 23716483)) (n (quad 23915971 24115646 24315497 24515513) (quad 24715684 24916000 25116451 25317028))) (n (n (quad 25517722 25718524 25919426 26120420) (quad 26321498 26522653 26723878 26925166)) (n (quad 27126511 27327907 27529348 27730829) (quad 27932345 28133891 28335463 28537057)))) (n (n (n (quad 28738669 28940296 29141935 29343583) (quad 29545238 29746898 29948561 30150226)) (n (quad 30351892 30553558 30755224 30956890) (quad 31158556 31360222 31561888 31763554))) (quadraticTree 4 31965220 201666 0))))) (quadraticTree 8 35191876 201666 0)) (quadraticTree 9 86818372 201666 0))
def tailRank_116_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185744 198342) (quad 211567 225440 239979 255205))))) (n (n (n (n (quad 271136 287794 305196 323364) (quad 342316 362073 382653 404078)) (n (quad 426365 449536 473609 498605) (quad 524542 551442 579322 608204))) (n (n (quad 638106 669049 701051 734134) (quad 768315 803616 840055 877653)) (n (quad 916428 956402 997592 1040020) (quad 1083704 1128665 1174921 1222494)))) (n (n (n (quad 1271401 1321664 1373301 1426333) (quad 1480778 1536658 1593990 1652796)) (n (quad 1713094 1774905 1838247 1903142) (quad 1969607 2037664 2107331 2178629))) (n (n (quad 2251576 2326194 2402500 2480516) (quad 2560260 2641753 2725013 2810062)) (n (quad 2896917 2985600 3076129 3168525) (quad 3262806 3358994 3457106 3557164)))))) (n (n (n (n (n (quad 3659186 3763193 3869203 3977238) (quad 4087315 4199456 4313679 4430005)) (n (quad 4548452 4669042 4791792 4916724) (quad 5043856 5173209 5304801 5438654))) (n (n (quad 5574785 5713216 5853965 5997053) (quad 6142498 6290322 6440542 6593180)) (n (quad 6748254 6905785 7065791 7228294) (quad 7393311 7560864 7730971 7903653)))) (n (n (n (quad 8078928 8256818 8437340 8620516) (quad 8806364 8994905 9186157 9380142)) (n (quad 9576877 9776384 9978681 10183789) (quad 10391726 10602513 10816168 11032711))) (n (n (quad 11252161 11474537 11699858 11928143) (quad 12159410 12393677 12630962 12871282)) (n (quad 13114654 13361095 13610621 13863248) (quad 14118992 14377868 14639891 14905076))))) (n (n (n (n (quad 15173437 15444988 15719743 15997715) (quad 16278917 16563362 16851062 17142029)) (n (quad 17436275 17733811 18034648 18338797) (quad 18646268 18957071 19271216 19588712))) (n (n (quad 19909568 20233793 20561395 20892382) (quad 21226762 21564542 21905729 22250330)) (n (quad 22598351 22949798 23304677 23662993) (quad 24024751 24389956 24758612 25130723)))) (n (n (n (quad 25506293 25885325 26267822 26653787) (quad 27043222 27436129 27832510 28232366)) (n (quad 28635698 29042507 29452793 29866556) (quad 30283796 30704513 31128707 31556378))) (quadraticTree 4 31987526 434625 3477))))) (quadraticTree 8 39358766 490257 3477)) (quadraticTree 9 278353838 1380369 3477))
theorem rank_eq_116_56 : buildWUTables 116 56 = (baseRank_116_56, tailRank_116_56) := by
  decide +kernel
private theorem baseStats_116_56 : tailBase 116 56 = (201666, 16434620, 13534650, 1449341090) := by decide +kernel
private theorem plateStats_116_56 : tailPlate 116 56 = (3477, 268166) := by decide +kernel
theorem groupStats_378_116_56 : statsWU 378 116 56 = (1116117, 242304017, 84062308, 62509977713) :=
  statsWU_of_cached (by decide) baseStats_116_56 plateStats_116_56 (by decide +kernel)

end Koala7000.Anchor25QCert
