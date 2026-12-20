import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_56_26 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 836 1697 2586) (quad 4304 6072 7891 10531)) (n (quad 13242 16025 19618 23300) (quad 27072 31640 36312 41089))) (n (n (quad 46645 52317 58106 64654) (quad 71327 78126 85661 93327)) (n (quad 101125 109633 118275 127052) (quad 136511 146105 155837 166221)))) (n (n (n (quad 176742 187401 198684 210102) (quad 221661 233812 246100 258528)) (n (quad 271520 284647 297917 311719) (quad 325658 339739 354324 369044))) (n (n (quad 383909 399246 414720 430338) (quad 446400 462597 478941 495697)) (n (quad 512590 529629 547052 564610) (quad 582317 600376 618572 636916))))) (n (n (n (n (quad 655584 674387 693341 712587) (quad 731970 751503 771300 791232)) (n (quad 811317 831634 852088 872694) (quad 893504 914449 935549 956821))) (n (n (quad 978230 999793 1021500 1043343) (quad 1065312 1087425 1109646 1131993)) (n (quad 1154457 1177029 1199701 1222465) (quad 1245313 1268238 1291233 1314291)))) (n (n (n (quad 1337406 1360572 1383783 1407034) (quad 1430320 1453636 1476978 1500342)) (n (quad 1523724 1547121 1570530 1593948) (quad 1617373 1640803 1664236 1687671))) (quadraticTree 4 1711107 23436 0)))) (quadraticTree 7 2086083 23436 0)) (quadraticTree 8 5085891 23436 0)) (quadraticTree 9 11085507 23436 0))
def tailRank_56_26 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11934 13582 15392 17375)))) (n (n (n (quad 19539 21895 24451 27219) (quad 30206 33424 36881 40588)) (n (quad 44553 48788 53300 58101) (quad 63199 68605 74327 80377))) (n (n (quad 86762 93494 100581 108034) (quad 115861 124074 132680 141691)) (n (quad 151115 160963 171243 181967) (quad 193142 204780 216889 229480))))) (n (n (n (n (quad 242561 256144 270236 284849) (quad 299991 315673 331903 348693)) (n (quad 366050 383986 402509 421630) (quad 441357 461702 482672 504279))) (n (n (quad 526531 549439 573011 597258) (quad 622188 647811 674136 701172)) (n (quad 728928 757413 786635 816602) (quad 847322 878802 911049 944070)))) (n (n (n (quad 977871 1012458 1047837 1084013) (quad 1120991 1158776 1197372 1236783)) (n (quad 1277013 1318065 1359942 1402647) (quad 1446182 1490549 1535750 1581786))) (quadraticTree 4 1628658 47709 837)))) (quadraticTree 7 2492442 61101 837)) (quadraticTree 8 17116506 168237 837)) (quadraticTree 9 87504858 382509 837))
theorem rank_eq_56_26 : buildWUTables 56 26 = (baseRank_56_26, tailRank_56_26) := by
  decide +kernel
private theorem baseStats_56_26 : tailBase 56 26 = (23436, 913725, 751410, 38654055) := by decide +kernel
private theorem plateStats_56_26 : tailPlate 56 26 = (837, 31041) := by decide +kernel
theorem groupStats_171_56_26 : statsWU 171 56 26 = (120528, 11933667, 4352166, 1398281877) :=
  statsWU_of_cached (by decide) baseStats_56_26 plateStats_56_26 (by decide +kernel)
theorem groupStats_179_56_26 : statsWU 179 56 26 = (127224, 13108815, 4600494, 1604555505) :=
  statsWU_of_cached (by decide) baseStats_56_26 plateStats_56_26 (by decide +kernel)
theorem groupStats_187_56_26 : statsWU 187 56 26 = (133920, 14337531, 4848822, 1830060045) :=
  statsWU_of_cached (by decide) baseStats_56_26 plateStats_56_26 (by decide +kernel)

def baseRank_57_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 869 1765 2688) (quad 4476 6315 8205 10953)) (n (quad 13773 16665 20405 24235) (quad 28155 32910 37770 42735))) (n (n (quad 48519 54420 60438 67256) (quad 74200 81270 89118 97098)) (n (quad 105210 114075 123075 132210) (quad 142070 152065 162196 173022)))) (n (n (n (quad 183983 195080 206843 218740) (quad 230774 243444 256248 269189)) (n (quad 282737 296418 310237 324633) (quad 339162 353829 369044 384391))) (n (n (quad 399877 415881 432017 448292) (quad 465056 481951 498986 516480)) (n (quad 534105 551870 570065 588390) (quad 606856 625722 644718 663855))))) (n (n (n (n (quad 683363 703000 722779 742899) (quad 763148 783539 804242 825073)) (n (quad 846047 867303 888687 910214) (quad 931994 953901 975952 998226))) (n (n (quad 1020627 1043172 1065911 1088776) (quad 1111786 1134960 1158260 1181705)) (n (quad 1205285 1228991 1252814 1276745) (quad 1300776 1324899 1349106 1373390)))) (n (n (n (quad 1397744 1422161 1446635 1471160) (quad 1495730 1520340 1544985 1569660)) (n (quad 1594361 1619084 1643825 1668581) (quad 1693349 1718126 1742910 1767699))) (n (n (quad 1792491 1817285 1842080 1866875) (quad 1891670 1916465 1941260 1966055)) (n (quad 1990850 2015645 2040440 2065235) (quad 2090030 2114825 2139620 2164415)))))) (quadraticTree 7 2189210 24795 0)) (quadraticTree 8 5362970 24795 0)) (quadraticTree 9 11710490 24795 0))
def tailRank_57_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15399 17388)))) (n (n (n (quad 19561 21928 24499 27284) (quad 30292 33534 37019 40757)) (n (quad 44758 49032 53588 58437) (quad 63588 69051 74836 80953))) (n (n (quad 87411 94221 101392 108934) (quad 116857 125171 133885 143010)) (n (quad 152555 162530 172945 183810) (quad 195134 206928 219201 231963))))) (n (n (n (n (quad 245224 258994 273282 288099) (quad 303454 319357 335818 352847)) (n (quad 370453 388647 407438 426836) (quad 446851 467493 488771 510696))) (n (n (quad 533277 556524 580447 605056) (quad 630360 656370 683095 710545)) (n (quad 738730 767659 797341 827785) (quad 858999 890991 923769 957340)))) (n (n (n (quad 991711 1026889 1062880 1099690) (quad 1137325 1175790 1215090 1255230)) (n (quad 1296214 1338046 1380730 1424269) (quad 1468666 1513924 1560045 1607031))) (n (n (quad 1654884 1703605 1753195 1803655) (quad 1854985 1907185 1960255 2014195)) (n (quad 2069005 2124685 2181235 2238655) (quad 2296945 2356105 2416135 2477035)))))) (quadraticTree 7 2538805 62640 870)) (quadraticTree 8 17628085 174000 870)) (quadraticTree 9 90568885 396720 870))
theorem rank_eq_57_29 : buildWUTables 57 29 = (baseRank_57_29, tailRank_57_29) := by
  decide +kernel
private theorem baseStats_57_29 : tailBase 57 29 = (24795, 984550, 812000, 42406700) := by decide +kernel
private theorem plateStats_57_29 : tailPlate 57 29 = (870, 32915) := by decide +kernel
theorem groupStats_160_57_29 : statsWU 160 57 29 = (115275, 10801630, 4235160, 1189104980) :=
  statsWU_of_cached (by decide) baseStats_57_29 plateStats_57_29 (by decide +kernel)
theorem groupStats_161_57_29 : statsWU 161 57 29 = (116145, 10941700, 4268075, 1211656250) :=
  statsWU_of_cached (by decide) baseStats_57_29 plateStats_57_29 (by decide +kernel)
theorem groupStats_174_57_29 : statsWU 174 57 29 = (127455, 12841780, 4695970, 1531028030) :=
  statsWU_of_cached (by decide) baseStats_57_29 plateStats_57_29 (by decide +kernel)

def baseRank_58_32 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 899 1826 2780) (quad 4629 6531 8484 11325)) (n (quad 14241 17229 21095 25055) (quad 29105 34020 39045 44175))) (n (n (quad 50154 56256 62475 69524) (quad 76706 84014 92130 100386)) (n (quad 108774 117945 127260 136710) (quad 146915 157265 167750 178960)))) (n (n (n (quad 190315 201805 213990 226320) (quad 238785 251915 265190 278600)) (n (quad 292645 306835 321160 336090) (quad 351165 366375 382160 398090))) (n (n (quad 414155 430765 447520 464410) (quad 481815 499365 517050 535220)) (n (quad 553535 571985 590890 609940) (quad 629125 648735 668490 688380))))) (n (n (n (n (quad 708665 729095 749660 770590) (quad 791665 812875 834420 856110)) (n (quad 877935 900065 922340 944750) (quad 967435 990265 1013230 1036440))) (n (n (quad 1059795 1083285 1106990 1130840) (quad 1154825 1178995 1203310 1227760)) (n (quad 1252365 1277115 1302000 1327011) (quad 1352139 1377375 1402711 1428139)))) (n (n (n (quad 1453651 1479240 1504899 1530621) (quad 1556400 1582230 1608105 1634020)) (n (quad 1659970 1685950 1711956 1737984) (quad 1764030 1790091 1816164 1842246))) (n (n (quad 1868335 1894429 1920526 1946625) (quad 1972725 1998825 2024925 2051025)) (n (quad 2077125 2103225 2129325 2155425) (quad 2181525 2207625 2233725 2259825)))))) (quadraticTree 7 2285925 26100 0)) (quadraticTree 8 5626725 26100 0)) (quadraticTree 9 12308325 26100 0))
def tailRank_58_32 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17390)))) (n (n (n (quad 19565 21935 24510 27300) (quad 30315 33565 37060 40810)) (n (quad 44825 49115 53690 58560) (quad 63735 69225 75040 81190))) (n (n (quad 87685 94535 101750 109340) (quad 117315 125685 134460 143650)) (n (quad 153265 163315 173810 184760) (quad 196175 208065 220440 233310))))) (n (n (n (n (quad 246685 260575 274990 289940) (quad 305435 321485 338100 355290)) (n (quad 373065 391435 410410 430000) (quad 450215 471065 492560 514710))) (n (n (quad 537525 561015 585190 610060) (quad 635635 661925 688940 716690)) (n (quad 745185 774435 804450 835239) (quad 866811 899175 932339 966311)))) (n (n (n (quad 1001099 1036710 1073151 1110429) (quad 1148550 1187520 1227345 1268030)) (n (quad 1309580 1352000 1395294 1439466) (quad 1484520 1530459 1577286 1625004))) (n (n (quad 1673615 1723121 1773524 1824825) (quad 1877025 1930125 1984125 2039025)) (n (quad 2094825 2151525 2209125 2267625) (quad 2327025 2387325 2448525 2510625)))))) (quadraticTree 7 2573625 63900 900)) (quadraticTree 8 18068025 179100 900)) (quadraticTree 9 93293625 409500 900))
theorem rank_eq_58_32 : buildWUTables 58 32 = (baseRank_58_32, tailRank_58_32) := by
  decide +kernel
private theorem baseStats_58_32 : tailBase 58 32 = (26100, 1054875, 870145, 46242675) := by decide +kernel
private theorem plateStats_58_32 : tailPlate 58 32 = (900, 34655) := by decide +kernel
theorem groupStats_247_58_32 : statsWU 247 58 32 = (197100, 27132375, 7454595, 4537472175) :=
  statsWU_of_cached (by decide) baseStats_58_32 plateStats_58_32 (by decide +kernel)
theorem groupStats_248_58_32 : statsWU 248 58 32 = (198000, 27355575, 7489250, 4592825775) :=
  statsWU_of_cached (by decide) baseStats_58_32 plateStats_58_32 (by decide +kernel)
theorem groupStats_249_58_32 : statsWU 249 58 32 = (198900, 27579675, 7523905, 4648626675) :=
  statsWU_of_cached (by decide) baseStats_58_32 plateStats_58_32 (by decide +kernel)

def baseRank_75_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1469 2971 4512) (quad 7512 10581 13720 18310)) (n (quad 22998 27788 34015 40369) (quad 46852 54757 62814 71025))) (n (n (quad 80640 90429 100394 111742) (quad 123283 135019 148114 161418)) (n (quad 174933 189780 204849 220142) (quad 236737 253564 270625 288955)))) (n (n (n (quad 307524 326334 346377 366663) (quad 387195 408922 430896 453119)) (n (quad 476500 500129 524012 549012) (quad 574264 599770 626356 653192))) (n (n (quad 680287 708418 736803 765445) (quad 795086 824978 855132 886241)) (n (quad 917605 949229 981771 1014565) (quad 1047624 1081557 1115746 1150198))))) (n (n (n (n (quad 1185487 1221029 1256839 1293442) (quad 1330302 1367428 1405310 1443446)) (n (quad 1481853 1520972 1560349 1599995) (quad 1640316 1680892 1721742 1763223))) (n (n (quad 1804963 1846975 1889581 1932443) (quad 1975582 2019271 2063220 2107444)) (n (quad 2152181 2197175 2242449 2288192) (quad 2334196 2380478 2427192 2474164)))) (n (n (n (quad 2521419 2569062 2616967 2665153) (quad 2713690 2762486 2811568 2860957)) (n (quad 2910609 2960545 3010751 3061218) (quad 3111932 3162915 3214122 3265575))) (n (n (quad 3317261 3369170 3421289 3473641) (quad 3526180 3578929 3631876 3685010)) (n (quad 3738320 3791795 3845425 3899200) (quad 3953110 4007146 4061299 4115560)))))) (n (n (n (n (n (quad 4169921 4224374 4278911 4333525) (quad 4388209 4442956 4497760 4552615)) (n (quad 4607515 4662455 4717430 4772435) (quad 4827466 4882519 4937590 4992676))) (n (n (quad 5047774 5102881 5157995 5213114) (quad 5268236 5323360 5378485 5433610)) (n (quad 5488735 5543860 5598985 5654110) (quad 5709235 5764360 5819485 5874610)))) (quadraticTree 5 5929735 55125 0)) (quadraticTree 6 7693735 55125 0))) (quadraticTree 8 11221735 55125 0)) (quadraticTree 9 25333735 55125 0))
def tailRank_75_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30380 33667 37211 41025)) (n (quad 45120 49510 54205 59220) (quad 64565 70255 76300 82716))) (n (n (quad 89512 96705 104304 112325) (quad 120778 129679 139037 148869)) (n (quad 159184 169998 181321 193169) (quad 205551 218484 231977 246046))))) (n (n (n (n (quad 260701 275958 291826 308322) (quad 325455 343241 361690 380818)) (n (quad 400634 421155 442390 464355) (quad 487060 510521 534747 559755))) (n (n (quad 585554 612160 639583 667839) (quad 696937 726894 757719 789428)) (n (quad 822031 855544 889976 925344) (quad 961657 998931 1037176 1076408)))) (n (n (n (quad 1116636 1157877 1200140 1243441) (quad 1287790 1333203 1379689 1427265)) (n (quad 1475940 1525730 1576645 1628700) (quad 1681905 1736275 1791820 1848554))) (n (n (quad 1906488 1965635 2026006 2087614) (quad 2150470 2214586 2279974 2346645)) (n (quad 2414610 2483880 2554465 2626375) (quad 2699620 2774209 2850151 2927455)))))) (n (n (n (n (n (quad 3006129 3086181 3167619 3250450) (quad 3334681 3420319 3507370 3595840)) (n (quad 3685735 3777060 3869820 3964020) (quad 4059664 4156756 4255300 4355299))) (n (n (quad 4456756 4559674 4664055 4769901) (quad 4877214 4985995 5096245 5207965)) (n (quad 5321155 5435815 5551945 5669545) (quad 5788615 5909155 6031165 6154645)))) (quadraticTree 5 6279595 126420 1470)) (quadraticTree 6 11054155 173460 1470))) (quadraticTree 8 25119115 267540 1470)) (quadraticTree 9 141590155 643860 1470))
theorem rank_eq_75_34 : buildWUTables 75 34 = (baseRank_75_34, tailRank_75_34) := by
  decide +kernel
private theorem baseStats_75_34 : tailBase 75 34 = (55125, 2890265, 2370655, 164248735) := by decide +kernel
private theorem plateStats_75_34 : tailPlate 75 34 = (1470, 72975) := by decide +kernel
theorem groupStats_184_75_34 : statsWU 184 75 34 = (216825, 23830415, 10397905, 3039032185) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_185_75_34 : statsWU 185 75 34 = (218295, 24102365, 10470880, 3089342935) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_186_75_34 : statsWU 186 75 34 = (219765, 24375785, 10543855, 3140199055) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_194_75_34 : statsWU 194 75 34 = (231525, 26616065, 11127655, 3567034135) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_200_75_34 : statsWU 200 75 34 = (240345, 28358015, 11565505, 3911094985) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_201_75_34 : statsWU 201 75 34 = (241815, 28653485, 11638480, 3970484455) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_203_75_34 : statsWU 203 75 34 = (244755, 29248835, 11784430, 4091043565) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_204_75_34 : statsWU 204 75 34 = (246225, 29548715, 11857405, 4152219085) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_205_75_34 : statsWU 205 75 34 = (247695, 29850065, 11930380, 4213995835) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_206_75_34 : statsWU 206 75 34 = (249165, 30152885, 12003355, 4276376755) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_207_75_34 : statsWU 207 75 34 = (250635, 30457175, 12076330, 4339364785) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_208_75_34 : statsWU 208 75 34 = (252105, 30762935, 12149305, 4402962865) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_209_75_34 : statsWU 209 75 34 = (253575, 31070165, 12222280, 4467173935) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_210_75_34 : statsWU 210 75 34 = (255045, 31378865, 12295255, 4532000935) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_217_75_34 : statsWU 217 75 34 = (265335, 33580925, 12806080, 5003282935) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_224_75_34 : statsWU 224 75 34 = (275625, 35855015, 13316905, 5505897985) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_225_75_34 : statsWU 225 75 34 = (277095, 36185765, 13389880, 5580316735) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_230_75_34 : statsWU 230 75 34 = (284445, 37861565, 13754755, 5962413835) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_235_75_34 : statsWU 235 75 34 = (291795, 39574115, 14119630, 6361452685) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_239_75_34 : statsWU 239 75 34 = (297675, 40970615, 14411530, 6693128785) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_240_75_34 : statsWU 240 75 34 = (299145, 41323415, 14484505, 6777800785) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_244_75_34 : statsWU 244 75 34 = (305025, 42749315, 14776405, 7123588885) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_249_75_34 : statsWU 249 75 34 = (312375, 44564765, 15141280, 7572019735) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_250_75_34 : statsWU 250 75 34 = (313845, 44932265, 15214255, 7663894735) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_268_75_34 : statsWU 268 75 34 = (340305, 51798635, 16527805, 9446429965) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_269_75_34 : statsWU 269 75 34 = (341775, 52194065, 16600780, 9552800635) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_270_75_34 : statsWU 270 75 34 = (343245, 52590965, 16673755, 9659963635) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_271_75_34 : statsWU 271 75 34 = (344715, 52989335, 16746730, 9767921905) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_272_75_34 : statsWU 272 75 34 = (346185, 53389175, 16819705, 9876678385) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)

def baseRank_76_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1519 3074 4666) (quad 7772 10948 14195 18948)) (n (quad 23802 28758 35209 41789) (quad 48499 56690 65035 73535))) (n (n (quad 83499 93639 103956 115717) (quad 127673 139825 153398 167182)) (n (quad 181178 196569 212184 228024) (quad 245230 262670 280345 299354)))) (n (n (n (quad 318604 338096 358887 379923) (quad 401205 423748 446537 469574)) (n (quad 493832 518337 543090 569025) (quad 595206 621637 649209 677028))) (n (n (quad 705097 734268 763685 793354) (quad 824084 855061 886290 918541)) (n (quad 951038 983789 1017521 1051500) (quad 1085733 1120908 1156329 1192006))))) (n (n (n (n (quad 1228584 1265409 1302490 1340433) (quad 1378622 1417069 1456337 1495852)) (n (quad 1535625 1576180 1616981 1658042) (quad 1699844 1741893 1784202 1827213))) (n (n (quad 1870470 1913989 1958169 2002596) (quad 2047285 2092596 2138153 2183974)) (n (quad 2230376 2277025 2323938 2371393) (quad 2419094 2467061 2515529 2564244)))) (n (n (n (quad 2613225 2662668 2712357 2762314) (quad 2812692 2863317 2914210 2965485)) (n (quad 3017006 3068797 3120929 3173308) (quad 3225957 3278908 3332105 3385574))) (n (n (quad 3439304 3493281 3547530 3602001) (quad 3656719 3711671 3766845 3822229)) (n (quad 3877811 3933580 3989525 4045635) (quad 4101900 4158310 4214855 4271526)))))) (n (n (n (n (n (quad 4328314 4385210 4442206 4499294) (quad 4556466 4613715 4671034 4728416)) (n (quad 4785855 4843345 4900880 4958455) (quad 5016065 5073705 5131371 5189059))) (n (n (quad 5246765 5304486 5362219 5419961) (quad 5477710 5535464 5593221 5650980)) (n (quad 5708740 5766500 5824260 5882020) (quad 5939780 5997540 6055300 6113060)))) (quadraticTree 5 6170820 57760 0)) (quadraticTree 6 8019140 57760 0))) (quadraticTree 8 11715780 57760 0)) (quadraticTree 9 26502340 57760 0))
def tailRank_76_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41040)) (n (quad 45147 49552 54269 59310) (quad 64689 70418 76511 82980))) (n (n (quad 89839 97100 104777 112882) (quad 121429 130430 139899 149848)) (n (quad 160291 171240 182709 194710) (quad 207257 220362 234039 248300))))) (n (n (n (n (quad 263159 278628 294721 311450) (quad 328829 346870 365587 384992)) (n (quad 405099 425920 447469 469758) (quad 492801 516610 541199 566580))) (n (n (quad 592767 619772 647609 676290) (quad 705829 736238 767531 799720)) (n (quad 832819 866840 901797 937702) (quad 974569 1012410 1051239 1091068)))) (n (n (n (quad 1131911 1173780 1216689 1260650) (quad 1305677 1351782 1398979 1447280)) (n (quad 1496699 1547248 1598941 1651790) (quad 1705809 1761010 1817407 1875012))) (n (n (quad 1933839 1993900 2055209 2117778) (quad 2181620 2246748 2313174 2380910)) (n (quad 2449968 2520359 2592094 2665184) (quad 2739639 2815469 2892684 2971293)))))) (n (n (n (n (n (quad 3051305 3132729 3215573 3299845) (quad 3385553 3472704 3561305 3651363)) (n (quad 3742884 3835874 3930339 4026284) (quad 4123714 4222634 4323048 4424960))) (n (n (quad 4528374 4633293 4739720 4847658) (quad 4957109 5068075 5180558 5294559)) (n (quad 5410079 5527119 5645679 5765759) (quad 5887359 6010479 6135119 6261279)))) (quadraticTree 5 6388959 129200 1520)) (quadraticTree 6 11277279 177840 1520))) (quadraticTree 8 25723359 275120 1520)) (quadraticTree 9 145766879 664240 1520))
theorem rank_eq_76_37 : buildWUTables 76 37 = (baseRank_76_37, tailRank_76_37) := by
  decide +kernel
private theorem baseStats_76_37 : tailBase 76 37 = (57760, 3070780, 2530838, 176880500) := by decide +kernel
private theorem plateStats_76_37 : tailPlate 76 37 = (1520, 76741) := by decide +kernel
theorem groupStats_201_76_37 : statsWU 201 76 37 = (249280, 29596300, 12200204, 4104030020) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_203_76_37 : statsWU 203 76 37 = (252320, 30211900, 12353686, 4228689780) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_204_76_37 : statsWU 204 76 37 = (253840, 30521980, 12430427, 4291946100) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_205_76_37 : statsWU 205 76 37 = (255360, 30833580, 12507168, 4355824100) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_206_76_37 : statsWU 206 76 37 = (256880, 31146700, 12583909, 4420326820) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_207_76_37 : statsWU 207 76 37 = (258400, 31461340, 12660650, 4485457300) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_208_76_37 : statsWU 208 76 37 = (259920, 31777500, 12737391, 4551218580) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_209_76_37 : statsWU 209 76 37 = (261440, 32095180, 12814132, 4617613700) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_210_76_37 : statsWU 210 76 37 = (262960, 32414380, 12890873, 4684645700) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_211_76_37 : statsWU 211 76 37 = (264480, 32735100, 12967614, 4752317620) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_242_76_37 : statsWU 242 76 37 = (311600, 43431340, 15346585, 7184133700) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_243_76_37 : statsWU 243 76 37 = (313120, 43800700, 15423326, 7273888180) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_244_76_37 : statsWU 244 76 37 = (314640, 44171580, 15500067, 7364382900) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_245_76_37 : statsWU 245 76 37 = (316160, 44543980, 15576808, 7455620900) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_246_76_37 : statsWU 246 76 37 = (317680, 44917900, 15653549, 7547605220) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_247_76_37 : statsWU 247 76 37 = (319200, 45293340, 15730290, 7640338900) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_248_76_37 : statsWU 248 76 37 = (320720, 45670300, 15807031, 7733824980) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_249_76_37 : statsWU 249 76 37 = (322240, 46048780, 15883772, 7828066500) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_250_76_37 : statsWU 250 76 37 = (323760, 46428780, 15960513, 7923066500) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_251_76_37 : statsWU 251 76 37 = (325280, 46810300, 16037254, 8018828020) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_252_76_37 : statsWU 252 76 37 = (326800, 47193340, 16113995, 8115354100) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_253_76_37 : statsWU 253 76 37 = (328320, 47577900, 16190736, 8212647780) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_254_76_37 : statsWU 254 76 37 = (329840, 47963980, 16267477, 8310712100) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_255_76_37 : statsWU 255 76 37 = (331360, 48351580, 16344218, 8409550100) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_256_76_37 : statsWU 256 76 37 = (332880, 48740700, 16420959, 8509164820) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_257_76_37 : statsWU 257 76 37 = (334400, 49131340, 16497700, 8609559300) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_258_76_37 : statsWU 258 76 37 = (335920, 49523500, 16574441, 8710736580) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_259_76_37 : statsWU 259 76 37 = (337440, 49917180, 16651182, 8812699700) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_260_76_37 : statsWU 260 76 37 = (338960, 50312380, 16727923, 8915451700) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_261_76_37 : statsWU 261 76 37 = (340480, 50709100, 16804664, 9018995620) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_262_76_37 : statsWU 262 76 37 = (342000, 51107340, 16881405, 9123334500) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_263_76_37 : statsWU 263 76 37 = (343520, 51507100, 16958146, 9228471380) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_265_76_37 : statsWU 265 76 37 = (346560, 52311180, 17111628, 9441151300) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_266_76_37 : statsWU 266 76 37 = (348080, 52715500, 17188369, 9548700420) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_267_76_37 : statsWU 267 76 37 = (349600, 53121340, 17265110, 9657059700) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_268_76_37 : statsWU 268 76 37 = (351120, 53528700, 17341851, 9766232180) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_269_76_37 : statsWU 269 76 37 = (352640, 53937580, 17418592, 9876220900) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_270_76_37 : statsWU 270 76 37 = (354160, 54347980, 17495333, 9987028900) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_271_76_37 : statsWU 271 76 37 = (355680, 54759900, 17572074, 10098659220) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_272_76_37 : statsWU 272 76 37 = (357200, 55173340, 17648815, 10211114900) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_273_76_37 : statsWU 273 76 37 = (358720, 55588300, 17725556, 10324398980) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_274_76_37 : statsWU 274 76 37 = (360240, 56004780, 17802297, 10438514500) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_275_76_37 : statsWU 275 76 37 = (361760, 56422780, 17879038, 10553464500) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_276_76_37 : statsWU 276 76 37 = (363280, 56842300, 17955779, 10669252020) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_277_76_37 : statsWU 277 76 37 = (364800, 57263340, 18032520, 10785880100) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_278_76_37 : statsWU 278 76 37 = (366320, 57685900, 18109261, 10903351780) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_289_76_37 : statsWU 289 76 37 = (383040, 62434380, 18953412, 12252087300) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)

def baseRank_77_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1559 3155 4788) (quad 7976 11235 14565 19443)) (n (quad 24423 29505 36125 42875) (quad 49755 58160 66720 75435))) (n (n (quad 85659 96060 106638 118706) (quad 130970 143430 157358 171498)) (n (quad 185850 201645 217665 233910) (quad 251570 269465 287595 307109)))) (n (n (n (quad 326865 346863 368211 389805) (quad 411645 434798 458198 481845)) (n (quad 506766 531933 557348 583997) (quad 610892 638035 666373 694956))) (n (n (quad 723788 753775 784007 814488) (quad 846085 877926 910017 943184)) (n (quad 976595 1010256 1044954 1079895) (quad 1115087 1151276 1187708 1224391))))) (n (n (n (n (quad 1262032 1299915 1338050 1377103) (quad 1416398 1455945 1496371 1537038)) (n (quad 1577958 1619717 1661717 1703970) (quad 1747023 1790316 1833863 1878170))) (n (n (quad 1922717 1967518 2013040 2058801) (quad 2104817 2151514 2198450 2245641)) (n (quad 2293474 2341545 2389872 2438801) (quad 2487968 2537391 2587377 2637600)))) (n (n (n (quad 2688080 2739083 2790323 2841820) (quad 2893801 2946018 2998493 3051412)) (n (quad 3104567 3157980 3211798 3265851) (quad 3320163 3374840 3429752 3484923))) (n (n (quad 3540420 3596151 3652142 3708419) (quad 3764930 3821701 3878719 3935971)) (n (quad 3993445 4051129 4109011 4167080) (quad 4225325 4283735 4342300 4401010)))))) (n (n (n (n (n (quad 4459855 4518826 4577914 4637110) (quad 4696406 4755794 4815266 4874815)) (n (quad 4934434 4994116 5053855 5113645) (quad 5173480 5233355 5293265 5353205))) (n (n (quad 5413171 5473159 5533165 5593186) (quad 5653219 5713261 5773310 5833364)) (n (quad 5893421 5953480 6013540 6073600) (quad 6133660 6193720 6253780 6313840)))) (quadraticTree 5 6373900 60060 0)) (quadraticTree 6 8295820 60060 0))) (quadraticTree 8 12139660 60060 0)) (quadraticTree 9 27515020 60060 0))
def tailRank_77_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45149 49557 54277 59323) (quad 64708 70445 76547 83028))) (n (n (quad 89900 97177 104872 112998) (quad 121568 130596 140094 150076)) (n (quad 160555 171544 183056 195105) (quad 207703 220864 234601 248927))))) (n (n (n (n (quad 263855 279399 295571 312385) (quad 329854 347991 366809 386322)) (n (quad 406542 427483 449158 471580) (quad 494762 518718 543460 569002))) (n (n (quad 595357 622538 650558 679431) (quad 709169 739786 771295 803709)) (n (quad 837041 871305 906513 942679) (quad 979816 1017937 1057055 1097184)))) (n (n (n (quad 1138336 1180525 1223764 1268066) (quad 1313444 1359912 1407482 1456168)) (n (quad 1505983 1556940 1609052 1662333) (quad 1716795 1772452 1829317 1887403))) (n (n (quad 1946723 2007291 2069119 2132221) (quad 2196610 2262299 2329301 2397629)) (n (quad 2467295 2538311 2610689 2684440) (quad 2759575 2836105 2914040 2993390)))))) (n (n (n (n (n (quad 3074165 3156374 3240026 3325130) (quad 3411694 3499726 3589234 3680225)) (n (quad 3772706 3866684 3962165 4059155) (quad 4157660 4257685 4359235 4462315))) (n (n (quad 4566929 4673081 4780775 4890014) (quad 5000801 5113139 5227030 5342476)) (n (quad 5459479 5578040 5698160 5819840) (quad 5943080 6067880 6194240 6322160)))) (quadraticTree 5 6451640 131040 1560)) (quadraticTree 6 11418680 180960 1560))) (quadraticTree 8 26145080 280800 1560)) (quadraticTree 9 148948280 680160 1560))
theorem rank_eq_77_40 : buildWUTables 77 40 = (baseRank_77_40, tailRank_77_40) := by
  decide +kernel
private theorem baseStats_77_40 : tailBase 77 40 = (60060, 3235700, 2667600, 188856200) := by decide +kernel
private theorem plateStats_77_40 : tailPlate 77 40 = (1560, 79820) := by decide +kernel
theorem groupStats_247_77_40 : statsWU 247 77 40 = (326820, 46450820, 16316820, 7839710840) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_248_77_40 : statsWU 248 77 40 = (328380, 46837700, 16396640, 7935657080) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_249_77_40 : statsWU 249 77 40 = (329940, 47226140, 16476460, 8032378640) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_250_77_40 : statsWU 250 77 40 = (331500, 47616140, 16556280, 8129878640) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_251_77_40 : statsWU 251 77 40 = (333060, 48007700, 16636100, 8228160200) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_252_77_40 : statsWU 252 77 40 = (334620, 48400820, 16715920, 8327226440) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_255_77_40 : statsWU 255 77 40 = (339300, 49589540, 16955380, 8629164440) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_256_77_40 : statsWU 256 77 40 = (340860, 49988900, 17035200, 8731400600) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_257_77_40 : statsWU 257 77 40 = (342420, 50389820, 17115020, 8834437040) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_258_77_40 : statsWU 258 77 40 = (343980, 50792300, 17194840, 8938276880) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_259_77_40 : statsWU 259 77 40 = (345540, 51196340, 17274660, 9042923240) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_260_77_40 : statsWU 260 77 40 = (347100, 51601940, 17354480, 9148379240) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_261_77_40 : statsWU 261 77 40 = (348660, 52009100, 17434300, 9254648000) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_262_77_40 : statsWU 262 77 40 = (350220, 52417820, 17514120, 9361732640) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_263_77_40 : statsWU 263 77 40 = (351780, 52828100, 17593940, 9469636280) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_264_77_40 : statsWU 264 77 40 = (353340, 53239940, 17673760, 9578362040) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_265_77_40 : statsWU 265 77 40 = (354900, 53653340, 17753580, 9687913040) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_266_77_40 : statsWU 266 77 40 = (356460, 54068300, 17833400, 9798292400) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_267_77_40 : statsWU 267 77 40 = (358020, 54484820, 17913220, 9909503240) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_268_77_40 : statsWU 268 77 40 = (359580, 54902900, 17993040, 10021548680) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_269_77_40 : statsWU 269 77 40 = (361140, 55322540, 18072860, 10134431840) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_270_77_40 : statsWU 270 77 40 = (362700, 55743740, 18152680, 10248155840) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_271_77_40 : statsWU 271 77 40 = (364260, 56166500, 18232500, 10362723800) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_272_77_40 : statsWU 272 77 40 = (365820, 56590820, 18312320, 10478138840) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_273_77_40 : statsWU 273 77 40 = (367380, 57016700, 18392140, 10594404080) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_274_77_40 : statsWU 274 77 40 = (368940, 57444140, 18471960, 10711522640) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_275_77_40 : statsWU 275 77 40 = (370500, 57873140, 18551780, 10829497640) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_276_77_40 : statsWU 276 77 40 = (372060, 58303700, 18631600, 10948332200) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_281_77_40 : statsWU 281 77 40 = (379860, 60479900, 19030700, 11555507600) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_282_77_40 : statsWU 282 77 40 = (381420, 60919820, 19110520, 11679565040) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_283_77_40 : statsWU 283 77 40 = (382980, 61361300, 19190340, 11804503880) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_287_77_40 : statsWU 287 77 40 = (389220, 63142820, 19509620, 12313135640) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)

def baseRank_95_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2345 4734 7171) (quad 11945 16808 21761 29043)) (n (quad 36454 43996 53855 63881) (quad 74076 86573 99272 112175))) (n (n (quad 127362 142783 158440 176360) (quad 194543 212991 233678 254654)) (n (quad 275921 299400 323191 347296) (quad 373583 400202 427155 456257)))) (n (n (n (quad 485708 515510 547425 579703) (quad 612346 647063 682154 717621)) (n (quad 755120 793001 831266 871518) (quad 912157 953185 996152 1039509))) (n (n (quad 1083258 1128898 1174929 1221356) (quad 1269623 1318284 1367341 1418190)) (n (quad 1469431 1521072 1574452 1628227) (quad 1682401 1738266 1794524 1851185))))) (n (n (n (n (quad 1909484 1968179 2027276 2087963) (quad 2149044 2210531 2273555 2336976)) (n (quad 2400802 2466117 2531827 2597946) (quad 2665501 2733454 2801815 2871564))) (n (n (quad 2941709 3012266 3084158 3156449) (quad 3229151 3303140 3377526 3452327)) (n (quad 3528362 3604797 3681646 3759681) (quad 3838114 3916965 3996949 4077334)))) (n (n (n (quad 4158136 4240023 4322309 4405016) (quad 4488755 4572896 4657457 4743002)) (n (quad 4828947 4915316 5002616 5090319) (quad 5178445 5267454 5356864 5446701))) (n (n (quad 5537368 5628439 5719936 5812215) (quad 5904896 5998007 6091847 6186092)) (n (quad 6280766 6376121 6471879 6568070) (quad 6664889 6762114 6859771 6958008)))))) (n (n (n (n (n (quad 7056649 7155726 7255330 7355341) (quad 7455787 7556712 7658042 7759811)) (n (quad 7862006 7964609 8067650 8171069) (quad 8274895 8379112 8483706 8588660))) (n (n (quad 8694005 8799680 8905715 9012095) (quad 9118805 9225830 9333156 9440769)) (n (quad 9548655 9656801 9765194 9873821) (quad 9982670 10091729 10200986 10310430)))) (n (n (n (quad 10420050 10529835 10639775 10749860) (quad 10860080 10970426 11080889 11191460)) (n (quad 11302131 11412894 11523741 11634665) (quad 11745659 11856716 11967830 12078995))) (n (n (quad 12190205 12301455 12412740 12524055) (quad 12635396 12746759 12858140 12969536)) (n (quad 13080944 13192361 13303785 13415214) (quad 13526646 13638080 13749515 13860950))))) (quadraticTree 6 13972385 111435 0))) (quadraticTree 8 21104225 111435 0)) (quadraticTree 9 49631585 111435 0))
def tailRank_95_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83163))) (n (n (quad 90097 97453 105248 113496) (quad 122215 131419 141126 151350)) (n (quad 162110 173419 185296 197755) (quad 210814 224487 238793 253745))))) (n (n (n (n (quad 269362 285658 302651 320355) (quad 338789 357966 377905 398620)) (n (quad 420129 442446 465590 489574) (quad 514417 540133 566740 594252))) (n (n (quad 622688 652061 682390 713689) (quad 745976 779265 813575 848919)) (n (quad 885316 922780 961329 1000977) (quad 1041743 1083640 1126687 1170898)))) (n (n (n (quad 1216291 1262880 1310684 1359716) (quad 1409995 1461535 1514354 1568466)) (n (quad 1623890 1680639 1738732 1798183) (quad 1859010 1921227 1984853 2049901))) (n (n (quad 2116390 2184334 2253751 2324655) (quad 2397065 2470994 2546461 2623480)) (n (quad 2702069 2782242 2864018 2947410) (quad 3032437 3119113 3207456 3297480)))))) (n (n (n (n (n (quad 3389204 3482641 3577810 3674725) (quad 3773404 3873861 3976115 4080179)) (n (quad 4186072 4293808 4403405 4514877) (quad 4628242 4743514 4860710 4979845))) (n (n (quad 5100935 5223995 5349041 5476088) (quad 5605151 5736245 5869384 6004582)) (n (quad 6141853 6281210 6422666 6566234) (quad 6711926 6859754 7009730 7161865)))) (n (n (n (quad 7316170 7472656 7631333 7792211) (quad 7955300 8120609 8288147 8457923)) (n (quad 8629945 8804221 8980759 9159566) (quad 9340649 9524015 9709670 9897620))) (n (n (quad 10087871 10280428 10475296 10672480) (quad 10871984 11073812 11277968 11484455)) (n (quad 11693276 11904434 12117931 12333769) (quad 12551950 12772475 12995345 13220561))))) (quadraticTree 6 13448123 229908 2346))) (quadraticTree 8 32891771 380052 2346)) (quadraticTree 9 206758523 980628 2346))
theorem rank_eq_95_45 : buildWUTables 95 45 = (baseRank_95_45, tailRank_95_45) := by
  decide +kernel
private theorem baseStats_95_45 : tailBase 95 45 = (111435, 7423135, 6108455, 535413895) := by decide +kernel
private theorem plateStats_95_45 : tailPlate 95 45 = (2346, 148005) := by decide +kernel
theorem groupStats_278_95_45 : statsWU 278 95 45 = (543099, 87928471, 33341375, 16767491119) :=
  statsWU_of_cached (by decide) baseStats_95_45 plateStats_95_45 (by decide +kernel)
theorem groupStats_279_95_45 : statsWU 279 95 45 = (545445, 88583005, 33489380, 16950106105) :=
  statsWU_of_cached (by decide) baseStats_95_45 plateStats_95_45 (by decide +kernel)
theorem groupStats_280_95_45 : statsWU 280 95 45 = (547791, 89239885, 33637385, 17134032505) :=
  statsWU_of_cached (by decide) baseStats_95_45 plateStats_95_45 (by decide +kernel)
theorem groupStats_284_95_45 : statsWU 284 95 45 = (557175, 91890865, 34229405, 17882946085) :=
  statsWU_of_cached (by decide) baseStats_95_45 plateStats_95_45 (by decide +kernel)
theorem groupStats_289_95_45 : statsWU 289 95 45 = (568905, 95257375, 34969430, 18849157915) :=
  statsWU_of_cached (by decide) baseStats_95_45 plateStats_95_45 (by decide +kernel)
theorem groupStats_290_95_45 : statsWU 290 95 45 = (571251, 95937715, 35117435, 19046456515) :=
  statsWU_of_cached (by decide) baseStats_95_45 plateStats_95_45 (by decide +kernel)
theorem groupStats_291_95_45 : statsWU 291 95 45 = (573597, 96620401, 35265440, 19245118141) :=
  statsWU_of_cached (by decide) baseStats_95_45 plateStats_95_45 (by decide +kernel)
theorem groupStats_292_95_45 : statsWU 292 95 45 = (575943, 97305433, 35413445, 19445147485) :=
  statsWU_of_cached (by decide) baseStats_95_45 plateStats_95_45 (by decide +kernel)
theorem groupStats_293_95_45 : statsWU 293 95 45 = (578289, 97992811, 35561450, 19646549239) :=
  statsWU_of_cached (by decide) baseStats_95_45 plateStats_95_45 (by decide +kernel)
theorem groupStats_332_95_45 : statsWU 332 95 45 = (669783, 126630433, 41333645, 28621714165) :=
  statsWU_of_cached (by decide) baseStats_95_45 plateStats_95_45 (by decide +kernel)
theorem groupStats_333_95_45 : statsWU 333 95 45 = (672129, 127411651, 41481650, 28881859759) :=
  statsWU_of_cached (by decide) baseStats_95_45 plateStats_95_45 (by decide +kernel)

def baseRank_115_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3419 6893 10424) (quad 17368 24421 31584 42152)) (n (quad 52880 63768 78050 92540) (quad 107237 125314 143644 162225))) (n (n (quad 184169 206408 228939 254813) (quad 281021 307559 337417 367645)) (n (quad 398238 432125 466415 501102) (quad 539054 577439 616250 658294)))) (n (n (n (quad 700798 743754 789908 836546) (quad 883659 933932 984710 1035983)) (n (quad 1090375 1145290 1200717 1259219) (quad 1318259 1377825 1440419 1503563))) (n (n (quad 1567244 1633903 1701121 1768884) (quad 1839572 1910825 1982628 2057300)) (n (quad 2132540 2208332 2286935 2366107) (quad 2445833 2528310 2611358 2694959))))) (n (n (n (n (quad 2781253 2868117 2955536 3045587) (quad 3136210 3227387 3321138 3415460)) (n (quad 3510338 3607729 3705693 3804212) (quad 3905186 4006732 4108835 4213332))) (n (n (quad 4318403 4424030 4531993 4640529) (quad 4749623 4860992 4972936 5085437)) (n (quad 5200155 5315447 5431298 5549305) (quad 5667888 5787029 5908268 6030082)))) (n (n (n (quad 6152456 6276867 6401855 6527402) (quad 6654928 6783030 6911693 7042274)) (n (quad 7173433 7305152 7438731 7572887) (quad 7707605 7844122 7981218 8118875))) (n (n (quad 8258273 8398249 8538788 8681007) (quad 8823806 8967167 9112150 9257712)) (n (quad 9403838 9551525 9699793 9848624) (quad 9998958 10149872 10301351 10454272)))))) (n (n (n (n (n (quad 10607775 10761842 10917293 11073325) (quad 11229923 11387844 11546348 11705417)) (n (quad 11865751 12026667 12188150 12350837) (quad 12514108 12677945 12842928 13008494))) (n (n (quad 13174628 13341847 13509651 13678022) (quad 13847420 14017402 14187953 14359470)) (n (quad 14531573 14704244 14877823 15051987) (quad 15226721 15402302 15578470 15755207)))) (n (n (n (quad 15932733 16110845 16289528 16468939) (quad 16648938 16829507 17010746 17192572)) (n (quad 17374970 17557977 17741573 17925740) (quad 18110458 18295765 18481585 18667956))) (n (n (quad 18854859 19042275 19230186 19418574) (quad 19607421 19796710 19986424 20176546)) (n (quad 20367060 20557950 20749200 20940795) (quad 21132720 21324960 21517501 21710329))))) (n (n (n (n (quad 21903430 22096791 22290399 22484241) (quad 22678305 22872579 23067051 23261710)) (n (quad 23456545 23651545 23846700 24042000) (quad 24237435 24432996 24628674 24824460))) (n (n (quad 25020346 25216324 25412386 25608525) (quad 25804734 26001006 26197335 26393715)) (n (quad 26590140 26786605 26983105 27179635) (quad 27376191 27572769 27769365 27965976)))) (n (n (n (quad 28162599 28359231 28555870 28752514) (quad 28949161 29145810 29342460 29539110)) (n (quad 29735760 29932410 30129060 30325710) (quad 30522360 30719010 30915660 31112310))) (quadraticTree 4 31308960 196650 0))))) (quadraticTree 8 34455360 196650 0)) (quadraticTree 9 84797760 196650 0))
def tailRank_115_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185744 198342) (quad 211567 225440 239979 255205))))) (n (n (n (n (quad 271136 287793 305194 323360) (quad 342309 362062 382637 404055)) (n (quad 426334 449495 473556 498538) (quad 524459 551340 579199 608057))) (n (n (quad 637932 668845 700814 733860) (quad 768001 803258 839649 877195)) (n (quad 915914 955827 996952 1039310) (quad 1082919 1127800 1173971 1221453)))) (n (n (n (quad 1270264 1320425 1371954 1424872) (quad 1479197 1534950 1592149 1650815)) (n (quad 1710966 1772623 1835804 1900530) (quad 1966819 2034692 2104167 2175265))) (n (n (quad 2248004 2322405 2398486 2476268) (quad 2555769 2637010 2720009 2804787)) (n (quad 2891362 2979755 3069984 3162070) (quad 3256031 3351888 3449659 3549365)))))) (n (n (n (n (n (quad 3651024 3754657 3860282 3967920) (quad 4077589 4189310 4303101 4418983)) (n (quad 4536974 4657095 4779364 4903802) (quad 5030427 5159260 5290319 5423625))) (n (n (quad 5559196 5697053 5837214 5979700) (quad 6124529 6271722 6421297 6573275)) (n (quad 6727674 6884515 7043816 7205598) (quad 7369879 7536680 7706019 7877917)))) (n (n (n (quad 8052392 8229465 8409154 8591480) (quad 8776461 8964118 9154469 9347535)) (n (quad 9543334 9741887 9943212 10147330) (quad 10354259 10564019 10776629 10992108))) (n (n (quad 11210475 11431749 11655948 11883090) (quad 12113193 12346274 12582350 12821438)) (n (quad 13063554 13308714 13556934 13808229) (quad 14062614 14320104 14580713 14844455))))) (n (n (n (n (quad 15111344 15381393 15654615 15931023) (quad 16210629 16493445 16779483 17068754)) (n (quad 17361269 17657039 17956074 18258384) (quad 18563979 18872868 19185060 19500564))) (n (n (quad 19819388 20141540 20467028 20795859) (quad 21128040 21463578 21802479 22144749)) (n (quad 22490394 22839419 23191829 23547629) (quad 23906823 24269415 24635409 25004808)))) (n (n (n (quad 25377615 25753833 26133464 26516510) (quad 26902973 27292854 27686154 28082874)) (n (quad 28483014 28886574 29293554 29703954) (quad 30117774 30535014 30955674 31379754))) (quadraticTree 4 31807254 430920 3420))))) (quadraticTree 8 39112374 485640 3420)) (quadraticTree 9 275065014 1361160 3420))
theorem rank_eq_115_56 : buildWUTables 115 56 = (baseRank_115_56, tailRank_115_56) := by
  decide +kernel
private theorem baseStats_115_56 : tailBase 115 56 = (196650, 15887040, 13087960, 1388915010) := by decide +kernel
private theorem plateStats_115_56 : tailPlate 115 56 = (3420, 261554) := by decide +kernel
theorem groupStats_263_115_56 : statsWU 263 115 56 = (706230, 112197660, 52059506, 20534345190) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_291_115_56 : statsWU 291 115 56 = (801990, 138771060, 59383018, 27914712030) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)

end Koala7000.Anchor25QCert
