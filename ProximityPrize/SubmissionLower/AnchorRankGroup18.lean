import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_56_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 831 1686 2570) (quad 4276 6032 7839 10460)) (n (quad 13151 15915 19480 23134) (quad 26879 31410 36046 40788))) (n (n (quad 46298 51926 57672 64165) (quad 70786 77534 85005 92611)) (n (quad 100350 108785 117359 126070) (quad 135448 144969 154629 164928)))) (n (n (n (quad 175371 185957 197150 208491) (quad 219974 232036 244244 256598)) (n (quad 269497 282546 295739 309449) (quad 323307 337313 351802 366443))) (n (n (quad 381230 396472 411864 427406) (quad 443369 459486 475751 492409)) (n (quad 509219 526181 543502 560979) (quad 578606 596564 614676 632942))))) (n (n (n (n (quad 651505 670226 689099 708241) (quad 727539 746993 766682 786531)) (n (quad 806534 826744 847112 867638) (quad 888337 909198 930215 951377))) (n (n (quad 972700 994151 1015746 1037475) (quad 1059331 1081304 1103411 1125618)) (n (quad 1147942 1170374 1192906 1215530) (quad 1238238 1261023 1283878 1306796)))) (n (n (n (quad 1329771 1352797 1375868 1398979) (quad 1422125 1445301 1468503 1491727)) (n (quad 1514969 1538226 1561495 1584773) (quad 1608058 1631348 1654641 1677936))) (quadraticTree 4 1701232 23296 0)))) (quadraticTree 7 2073968 23296 0)) (quadraticTree 8 5055856 23296 0)) (quadraticTree 9 11019632 23296 0))
def tailRank_56_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10439) (quad 11932 13577 15384 17361)))) (n (n (n (quad 19519 21865 24411 27164) (quad 30136 33334 36771 40453)) (n (quad 44393 48598 53080 57846) (quad 62909 68275 73957 79962))) (n (n (quad 86302 92984 100021 107419) (quad 115191 123344 131890 140836)) (n (quad 150195 159973 170183 180832) (quad 191932 203490 215519 228025))))) (n (n (n (n (quad 241021 254514 268516 283034) (quad 298081 313663 329793 346478)) (n (quad 363730 381556 399969 418975) (quad 438587 458812 479662 501144))) (n (n (quad 523270 546047 569486 593595) (quad 618384 643861 670036 696917)) (n (quad 724513 752833 781885 811677) (quad 842217 873512 905569 938395)))) (n (n (n (quad 971996 1006378 1041547 1077508) (quad 1114266 1151826 1190192 1229368)) (n (quad 1269358 1310165 1351792 1394242) (quad 1437517 1481619 1526550 1572311))) (quadraticTree 4 1618903 47424 832)))) (quadraticTree 7 2477527 60736 832)) (quadraticTree 8 17014231 167232 832)) (quadraticTree 9 86982103 380224 832))
theorem rank_eq_56_25 : buildWUTables 56 25 = (baseRank_56_25, tailRank_56_25) := by
  decide +kernel
private theorem baseStats_56_25 : tailBase 56 25 = (23296, 907920, 743860, 38404080) := by decide +kernel
private theorem plateStats_56_25 : tailPlate 56 25 = (832, 30771) := by decide +kernel
theorem groupStats_179_56_25 : statsWU 179 56 25 = (126464, 13030160, 4559464, 1594951280) :=
  statsWU_of_cached (by decide) baseStats_56_25 plateStats_56_25 (by decide +kernel)
theorem groupStats_180_56_25 : statsWU 180 56 25 = (127296, 13179920, 4590235, 1621908080) :=
  statsWU_of_cached (by decide) baseStats_56_25 plateStats_56_25 (by decide +kernel)
theorem groupStats_181_56_25 : statsWU 181 56 25 = (128128, 13330512, 4621006, 1649165232) :=
  statsWU_of_cached (by decide) baseStats_56_25 plateStats_56_25 (by decide +kernel)
theorem groupStats_183_56_25 : statsWU 183 56 25 = (129792, 13634192, 4682548, 1704587248) :=
  statsWU_of_cached (by decide) baseStats_56_25 plateStats_56_25 (by decide +kernel)

def baseRank_57_28 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 869 1765 2688) (quad 4476 6315 8205 10953)) (n (quad 13773 16665 20405 24235) (quad 28155 32910 37770 42735))) (n (n (quad 48519 54420 60438 67256) (quad 74200 81270 89118 97098)) (n (quad 105210 114075 123075 132210) (quad 142070 152065 162196 173022)))) (n (n (n (quad 183983 195080 206843 218740) (quad 230774 243444 256248 269189)) (n (quad 282737 296418 310237 324633) (quad 339162 353829 369044 384391))) (n (n (quad 399877 415881 432017 448292) (quad 465056 481951 498986 516480)) (n (quad 534105 551870 570065 588390) (quad 606856 625722 644718 663855))))) (n (n (n (n (quad 683363 703000 722779 742899) (quad 763148 783539 804242 825073)) (n (quad 846047 867303 888687 910214) (quad 931994 953901 975952 998226))) (n (n (quad 1020627 1043172 1065911 1088776) (quad 1111786 1134960 1158260 1181705)) (n (quad 1205285 1228991 1252814 1276745) (quad 1300776 1324899 1349106 1373390)))) (n (n (n (quad 1397744 1422161 1446635 1471160) (quad 1495730 1520340 1544985 1569660)) (n (quad 1594361 1619084 1643825 1668581) (quad 1693349 1718126 1742910 1767699))) (n (n (quad 1792491 1817285 1842080 1866875) (quad 1891670 1916465 1941260 1966055)) (n (quad 1990850 2015645 2040440 2065235) (quad 2090030 2114825 2139620 2164415)))))) (quadraticTree 7 2189210 24795 0)) (quadraticTree 8 5362970 24795 0)) (quadraticTree 9 11710490 24795 0))
def tailRank_57_28 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15399 17388)))) (n (n (n (quad 19561 21928 24499 27284) (quad 30292 33534 37019 40757)) (n (quad 44758 49032 53588 58437) (quad 63588 69051 74836 80953))) (n (n (quad 87411 94221 101392 108934) (quad 116857 125171 133885 143010)) (n (quad 152555 162530 172945 183810) (quad 195134 206928 219201 231963))))) (n (n (n (n (quad 245224 258994 273282 288099) (quad 303454 319357 335818 352847)) (n (quad 370453 388647 407438 426836) (quad 446851 467493 488771 510696))) (n (n (quad 533277 556524 580447 605056) (quad 630360 656370 683095 710545)) (n (quad 738730 767659 797341 827785) (quad 858999 890991 923769 957340)))) (n (n (n (quad 991711 1026889 1062880 1099690) (quad 1137325 1175790 1215090 1255230)) (n (quad 1296214 1338046 1380730 1424269) (quad 1468666 1513924 1560045 1607031))) (n (n (quad 1654884 1703605 1753195 1803655) (quad 1854985 1907185 1960255 2014195)) (n (quad 2069005 2124685 2181235 2238655) (quad 2296945 2356105 2416135 2477035)))))) (quadraticTree 7 2538805 62640 870)) (quadraticTree 8 17628085 174000 870)) (quadraticTree 9 90568885 396720 870))
theorem rank_eq_57_28 : buildWUTables 57 28 = (baseRank_57_28, tailRank_57_28) := by
  decide +kernel
private theorem baseStats_57_28 : tailBase 57 28 = (24795, 984550, 812000, 42406700) := by decide +kernel
private theorem plateStats_57_28 : tailPlate 57 28 = (870, 32915) := by decide +kernel
theorem groupStats_160_57_28 : statsWU 160 57 28 = (115275, 10801630, 4235160, 1189104980) :=
  statsWU_of_cached (by decide) baseStats_57_28 plateStats_57_28 (by decide +kernel)
theorem groupStats_161_57_28 : statsWU 161 57 28 = (116145, 10941700, 4268075, 1211656250) :=
  statsWU_of_cached (by decide) baseStats_57_28 plateStats_57_28 (by decide +kernel)
theorem groupStats_174_57_28 : statsWU 174 57 28 = (127455, 12841780, 4695970, 1531028030) :=
  statsWU_of_cached (by decide) baseStats_57_28 plateStats_57_28 (by decide +kernel)

def baseRank_58_31 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 899 1826 2780) (quad 4629 6531 8484 11325)) (n (quad 14241 17229 21095 25055) (quad 29105 34020 39045 44175))) (n (n (quad 50154 56256 62475 69524) (quad 76706 84014 92130 100386)) (n (quad 108774 117945 127260 136710) (quad 146915 157265 167750 178960)))) (n (n (n (quad 190315 201805 213990 226320) (quad 238785 251915 265190 278600)) (n (quad 292645 306835 321160 336090) (quad 351165 366375 382160 398090))) (n (n (quad 414155 430765 447520 464410) (quad 481815 499365 517050 535220)) (n (quad 553535 571985 590890 609940) (quad 629125 648735 668490 688380))))) (n (n (n (n (quad 708665 729095 749660 770590) (quad 791665 812875 834420 856110)) (n (quad 877935 900065 922340 944750) (quad 967435 990265 1013230 1036440))) (n (n (quad 1059795 1083285 1106990 1130840) (quad 1154825 1178995 1203310 1227760)) (n (quad 1252365 1277115 1302000 1327011) (quad 1352139 1377375 1402711 1428139)))) (n (n (n (quad 1453651 1479240 1504899 1530621) (quad 1556400 1582230 1608105 1634020)) (n (quad 1659970 1685950 1711956 1737984) (quad 1764030 1790091 1816164 1842246))) (n (n (quad 1868335 1894429 1920526 1946625) (quad 1972725 1998825 2024925 2051025)) (n (quad 2077125 2103225 2129325 2155425) (quad 2181525 2207625 2233725 2259825)))))) (quadraticTree 7 2285925 26100 0)) (quadraticTree 8 5626725 26100 0)) (quadraticTree 9 12308325 26100 0))
def tailRank_58_31 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17390)))) (n (n (n (quad 19565 21935 24510 27300) (quad 30315 33565 37060 40810)) (n (quad 44825 49115 53690 58560) (quad 63735 69225 75040 81190))) (n (n (quad 87685 94535 101750 109340) (quad 117315 125685 134460 143650)) (n (quad 153265 163315 173810 184760) (quad 196175 208065 220440 233310))))) (n (n (n (n (quad 246685 260575 274990 289940) (quad 305435 321485 338100 355290)) (n (quad 373065 391435 410410 430000) (quad 450215 471065 492560 514710))) (n (n (quad 537525 561015 585190 610060) (quad 635635 661925 688940 716690)) (n (quad 745185 774435 804450 835239) (quad 866811 899175 932339 966311)))) (n (n (n (quad 1001099 1036710 1073151 1110429) (quad 1148550 1187520 1227345 1268030)) (n (quad 1309580 1352000 1395294 1439466) (quad 1484520 1530459 1577286 1625004))) (n (n (quad 1673615 1723121 1773524 1824825) (quad 1877025 1930125 1984125 2039025)) (n (quad 2094825 2151525 2209125 2267625) (quad 2327025 2387325 2448525 2510625)))))) (quadraticTree 7 2573625 63900 900)) (quadraticTree 8 18068025 179100 900)) (quadraticTree 9 93293625 409500 900))
theorem rank_eq_58_31 : buildWUTables 58 31 = (baseRank_58_31, tailRank_58_31) := by
  decide +kernel
private theorem baseStats_58_31 : tailBase 58 31 = (26100, 1054875, 870145, 46242675) := by decide +kernel
private theorem plateStats_58_31 : tailPlate 58 31 = (900, 34655) := by decide +kernel
theorem groupStats_151_58_31 : statsWU 151 58 31 = (110700, 9895575, 4127715, 1032382575) :=
  statsWU_of_cached (by decide) baseStats_58_31 plateStats_58_31 (by decide +kernel)
theorem groupStats_152_58_31 : statsWU 152 58 31 = (111600, 10032375, 4162370, 1053176175) :=
  statsWU_of_cached (by decide) baseStats_58_31 plateStats_58_31 (by decide +kernel)
theorem groupStats_153_58_31 : statsWU 153 58 31 = (112500, 10170075, 4197025, 1074244275) :=
  statsWU_of_cached (by decide) baseStats_58_31 plateStats_58_31 (by decide +kernel)
theorem groupStats_154_58_31 : statsWU 154 58 31 = (113400, 10308675, 4231680, 1095588675) :=
  statsWU_of_cached (by decide) baseStats_58_31 plateStats_58_31 (by decide +kernel)
theorem groupStats_155_58_31 : statsWU 155 58 31 = (114300, 10448175, 4266335, 1117211175) :=
  statsWU_of_cached (by decide) baseStats_58_31 plateStats_58_31 (by decide +kernel)
theorem groupStats_156_58_31 : statsWU 156 58 31 = (115200, 10588575, 4300990, 1139113575) :=
  statsWU_of_cached (by decide) baseStats_58_31 plateStats_58_31 (by decide +kernel)
theorem groupStats_157_58_31 : statsWU 157 58 31 = (116100, 10729875, 4335645, 1161297675) :=
  statsWU_of_cached (by decide) baseStats_58_31 plateStats_58_31 (by decide +kernel)
theorem groupStats_247_58_31 : statsWU 247 58 31 = (197100, 27132375, 7454595, 4537472175) :=
  statsWU_of_cached (by decide) baseStats_58_31 plateStats_58_31 (by decide +kernel)
theorem groupStats_248_58_31 : statsWU 248 58 31 = (198000, 27355575, 7489250, 4592825775) :=
  statsWU_of_cached (by decide) baseStats_58_31 plateStats_58_31 (by decide +kernel)
theorem groupStats_249_58_31 : statsWU 249 58 31 = (198900, 27579675, 7523905, 4648626675) :=
  statsWU_of_cached (by decide) baseStats_58_31 plateStats_58_31 (by decide +kernel)

def baseRank_76_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1516 3067 4656) (quad 7754 10922 14161 18901)) (n (quad 23742 28685 35118 41680) (quad 48372 56540 64862 73339))) (n (n (quad 83275 93387 103676 115404) (quad 127327 139446 152981 166727)) (n (quad 180685 196033 211605 227402) (quad 244560 261952 279579 298535)))) (n (n (n (quad 317732 337171 357904 378882) (quad 400106 422586 445313 468288)) (n (quad 492481 516921 541612 567480) (quad 593597 619964 647470 675223))) (n (n (quad 703229 732332 761684 791288) (quad 821951 852861 884026 916208)) (n (quad 948639 981324 1014988 1048899) (quad 1083067 1118172 1153526 1189136))))) (n (n (n (n (quad 1225645 1262401 1299416 1337288) (quad 1375409 1413788 1452986 1492431)) (n (quad 1532137 1572620 1613352 1654344) (quad 1696075 1738053 1780294 1823232))) (n (n (quad 1866419 1909868 1953976 1998331) (quad 2042951 2088188 2133674 2179424)) (n (quad 2225753 2272329 2319172 2366552) (quad 2414181 2462076 2510470 2559111)))) (n (n (n (quad 2608021 2657388 2707004 2756888) (quad 2807191 2857741 2908562 2959760)) (n (quad 3011207 3062924 3114980 3167283) (quad 3219859 3272732 3325854 3379248))) (n (n (quad 3432901 3486802 3540937 3595331) (quad 3649935 3704773 3759833 3815103)) (n (quad 3870571 3926226 3982057 4038053) (quad 4094204 4150500 4206931 4263488)))))) (n (n (n (n (n (quad 4320162 4376944 4433826 4490800) (quad 4547858 4604993 4662198 4719466)) (n (quad 4776791 4834167 4891588 4949049) (quad 5006545 5064071 5121623 5179197))) (n (n (quad 5236789 5294396 5352015 5409643) (quad 5467278 5524918 5582561 5640206)) (n (quad 5697852 5755498 5813144 5870790) (quad 5928436 5986082 6043728 6101374)))) (quadraticTree 5 6159020 57646 0)) (quadraticTree 6 8003692 57646 0))) (quadraticTree 8 11693036 57646 0)) (quadraticTree 9 26450412 57646 0))
def tailRank_76_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37218 41038)) (n (quad 45142 49544 54255 59290) (quad 64660 70380 76461 82918))) (n (n (quad 89762 97008 104667 112754) (quad 121280 130260 139705 149630)) (n (quad 160046 170968 182407 194378) (quad 206892 219964 233605 247830))))) (n (n (n (n (quad 262650 278080 294131 310818) (quad 328152 346148 364817 384174)) (n (quad 404230 425000 446495 468730) (quad 491716 515468 539997 565318))) (n (n (quad 591442 618384 646155 674770) (quad 704240 734580 765801 797918)) (n (quad 830942 864888 899767 935594) (quad 972380 1010140 1048885 1088630)))) (n (n (n (quad 1129386 1171168 1213987 1257858) (quad 1302792 1348804 1395905 1444110)) (n (quad 1493430 1543880 1595471 1648218) (quad 1702132 1757228 1813517 1871014))) (n (n (quad 1929730 1989679 2050873 2113325) (quad 2177047 2242052 2308352 2375959)) (n (quad 2444885 2515141 2586738 2659687) (quad 2733998 2809681 2886746 2965202)))))) (n (n (n (n (n (quad 3045058 3126323 3209005 3293112) (quad 3378652 3465632 3554059 3643940)) (n (quad 3735281 3828088 3922367 4018123) (quad 4115361 4214086 4314302 4416013))) (n (n (quad 4519223 4623935 4730152 4837877) (quad 4947112 5057859 5170120 5283896)) (n (quad 5399188 5515997 5634323 5754166) (quad 5875526 5998403 6122797 6248708)))) (quadraticTree 5 6376136 128945 1517)) (quadraticTree 6 11254808 177489 1517))) (quadraticTree 8 25672376 274577 1517)) (quadraticTree 9 145478968 662929 1517))
theorem rank_eq_76_36 : buildWUTables 76 36 = (baseRank_76_36, tailRank_76_36) := by
  decide +kernel
private theorem baseStats_76_36 : tailBase 76 36 = (57646, 3064340, 2522290, 176502950) := by decide +kernel
private theorem plateStats_76_36 : tailPlate 76 36 = (1517, 76516) := by decide +kernel
theorem groupStats_201_76_36 : statsWU 201 76 36 = (248788, 29537507, 12163306, 4095901517) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_203_76_36 : statsWU 203 76 36 = (251822, 30151892, 12316338, 4220315238) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_205_76_36 : statsWU 205 76 36 = (254856, 30772345, 12469370, 4347198635) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_206_76_36 : statsWU 206 76 36 = (256373, 31084847, 12545886, 4411574047) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_207_76_36 : statsWU 207 76 36 = (257890, 31398866, 12622402, 4476575980) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_208_76_36 : statsWU 208 76 36 = (259407, 31714402, 12698918, 4542207468) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_209_76_36 : statsWU 209 76 36 = (260924, 32031455, 12775434, 4608471545) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_210_76_36 : statsWU 210 76 36 = (262441, 32350025, 12851950, 4675371245) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_211_76_36 : statsWU 211 76 36 = (263958, 32670112, 12928466, 4742909602) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_213_76_36 : statsWU 213 76 36 = (266992, 33314837, 13081498, 4879914423) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_242_76_36 : statsWU 242 76 36 = (310985, 43345241, 15300462, 7169926045) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_243_76_36 : statsWU 243 76 36 = (312502, 43713872, 15376978, 7259503378) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_244_76_36 : statsWU 244 76 36 = (314019, 44084020, 15453494, 7349819490) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_245_76_36 : statsWU 245 76 36 = (315536, 44455685, 15530010, 7440877415) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_246_76_36 : statsWU 246 76 36 = (317053, 44828867, 15606526, 7532680187) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_247_76_36 : statsWU 247 76 36 = (318570, 45203566, 15683042, 7625230840) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_248_76_36 : statsWU 248 76 36 = (320087, 45579782, 15759558, 7718532408) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_249_76_36 : statsWU 249 76 36 = (321604, 45957515, 15836074, 7812587925) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_250_76_36 : statsWU 250 76 36 = (323121, 46336765, 15912590, 7907400425) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_251_76_36 : statsWU 251 76 36 = (324638, 46717532, 15989106, 8002972942) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_252_76_36 : statsWU 252 76 36 = (326155, 47099816, 16065622, 8099308510) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)

def baseRank_77_39 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1559 3155 4788) (quad 7976 11235 14565 19443)) (n (quad 24423 29505 36125 42875) (quad 49755 58160 66720 75435))) (n (n (quad 85659 96060 106638 118706) (quad 130970 143430 157358 171498)) (n (quad 185850 201645 217665 233910) (quad 251570 269465 287595 307109)))) (n (n (n (quad 326865 346863 368211 389805) (quad 411645 434798 458198 481845)) (n (quad 506766 531933 557348 583997) (quad 610892 638035 666373 694956))) (n (n (quad 723788 753775 784007 814488) (quad 846085 877926 910017 943184)) (n (quad 976595 1010256 1044954 1079895) (quad 1115087 1151276 1187708 1224391))))) (n (n (n (n (quad 1262032 1299915 1338050 1377103) (quad 1416398 1455945 1496371 1537038)) (n (quad 1577958 1619717 1661717 1703970) (quad 1747023 1790316 1833863 1878170))) (n (n (quad 1922717 1967518 2013040 2058801) (quad 2104817 2151514 2198450 2245641)) (n (quad 2293474 2341545 2389872 2438801) (quad 2487968 2537391 2587377 2637600)))) (n (n (n (quad 2688080 2739083 2790323 2841820) (quad 2893801 2946018 2998493 3051412)) (n (quad 3104567 3157980 3211798 3265851) (quad 3320163 3374840 3429752 3484923))) (n (n (quad 3540420 3596151 3652142 3708419) (quad 3764930 3821701 3878719 3935971)) (n (quad 3993445 4051129 4109011 4167080) (quad 4225325 4283735 4342300 4401010)))))) (n (n (n (n (n (quad 4459855 4518826 4577914 4637110) (quad 4696406 4755794 4815266 4874815)) (n (quad 4934434 4994116 5053855 5113645) (quad 5173480 5233355 5293265 5353205))) (n (n (quad 5413171 5473159 5533165 5593186) (quad 5653219 5713261 5773310 5833364)) (n (quad 5893421 5953480 6013540 6073600) (quad 6133660 6193720 6253780 6313840)))) (quadraticTree 5 6373900 60060 0)) (quadraticTree 6 8295820 60060 0))) (quadraticTree 8 12139660 60060 0)) (quadraticTree 9 27515020 60060 0))
def tailRank_77_39 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45149 49557 54277 59323) (quad 64708 70445 76547 83028))) (n (n (quad 89900 97177 104872 112998) (quad 121568 130596 140094 150076)) (n (quad 160555 171544 183056 195105) (quad 207703 220864 234601 248927))))) (n (n (n (n (quad 263855 279399 295571 312385) (quad 329854 347991 366809 386322)) (n (quad 406542 427483 449158 471580) (quad 494762 518718 543460 569002))) (n (n (quad 595357 622538 650558 679431) (quad 709169 739786 771295 803709)) (n (quad 837041 871305 906513 942679) (quad 979816 1017937 1057055 1097184)))) (n (n (n (quad 1138336 1180525 1223764 1268066) (quad 1313444 1359912 1407482 1456168)) (n (quad 1505983 1556940 1609052 1662333) (quad 1716795 1772452 1829317 1887403))) (n (n (quad 1946723 2007291 2069119 2132221) (quad 2196610 2262299 2329301 2397629)) (n (quad 2467295 2538311 2610689 2684440) (quad 2759575 2836105 2914040 2993390)))))) (n (n (n (n (n (quad 3074165 3156374 3240026 3325130) (quad 3411694 3499726 3589234 3680225)) (n (quad 3772706 3866684 3962165 4059155) (quad 4157660 4257685 4359235 4462315))) (n (n (quad 4566929 4673081 4780775 4890014) (quad 5000801 5113139 5227030 5342476)) (n (quad 5459479 5578040 5698160 5819840) (quad 5943080 6067880 6194240 6322160)))) (quadraticTree 5 6451640 131040 1560)) (quadraticTree 6 11418680 180960 1560))) (quadraticTree 8 26145080 280800 1560)) (quadraticTree 9 148948280 680160 1560))
theorem rank_eq_77_39 : buildWUTables 77 39 = (baseRank_77_39, tailRank_77_39) := by
  decide +kernel
private theorem baseStats_77_39 : tailBase 77 39 = (60060, 3235700, 2667600, 188856200) := by decide +kernel
private theorem plateStats_77_39 : tailPlate 77 39 = (1560, 79820) := by decide +kernel
theorem groupStats_247_77_39 : statsWU 247 77 39 = (326820, 46450820, 16316820, 7839710840) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_248_77_39 : statsWU 248 77 39 = (328380, 46837700, 16396640, 7935657080) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_249_77_39 : statsWU 249 77 39 = (329940, 47226140, 16476460, 8032378640) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_250_77_39 : statsWU 250 77 39 = (331500, 47616140, 16556280, 8129878640) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_251_77_39 : statsWU 251 77 39 = (333060, 48007700, 16636100, 8228160200) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_252_77_39 : statsWU 252 77 39 = (334620, 48400820, 16715920, 8327226440) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_256_77_39 : statsWU 256 77 39 = (340860, 49988900, 17035200, 8731400600) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_257_77_39 : statsWU 257 77 39 = (342420, 50389820, 17115020, 8834437040) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_258_77_39 : statsWU 258 77 39 = (343980, 50792300, 17194840, 8938276880) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_259_77_39 : statsWU 259 77 39 = (345540, 51196340, 17274660, 9042923240) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_260_77_39 : statsWU 260 77 39 = (347100, 51601940, 17354480, 9148379240) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_261_77_39 : statsWU 261 77 39 = (348660, 52009100, 17434300, 9254648000) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_262_77_39 : statsWU 262 77 39 = (350220, 52417820, 17514120, 9361732640) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_263_77_39 : statsWU 263 77 39 = (351780, 52828100, 17593940, 9469636280) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_264_77_39 : statsWU 264 77 39 = (353340, 53239940, 17673760, 9578362040) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_265_77_39 : statsWU 265 77 39 = (354900, 53653340, 17753580, 9687913040) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_266_77_39 : statsWU 266 77 39 = (356460, 54068300, 17833400, 9798292400) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_267_77_39 : statsWU 267 77 39 = (358020, 54484820, 17913220, 9909503240) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_268_77_39 : statsWU 268 77 39 = (359580, 54902900, 17993040, 10021548680) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_269_77_39 : statsWU 269 77 39 = (361140, 55322540, 18072860, 10134431840) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_270_77_39 : statsWU 270 77 39 = (362700, 55743740, 18152680, 10248155840) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_271_77_39 : statsWU 271 77 39 = (364260, 56166500, 18232500, 10362723800) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_272_77_39 : statsWU 272 77 39 = (365820, 56590820, 18312320, 10478138840) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_273_77_39 : statsWU 273 77 39 = (367380, 57016700, 18392140, 10594404080) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_274_77_39 : statsWU 274 77 39 = (368940, 57444140, 18471960, 10711522640) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_275_77_39 : statsWU 275 77 39 = (370500, 57873140, 18551780, 10829497640) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_276_77_39 : statsWU 276 77 39 = (372060, 58303700, 18631600, 10948332200) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_277_77_39 : statsWU 277 77 39 = (373620, 58735820, 18711420, 11068029440) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_281_77_39 : statsWU 281 77 39 = (379860, 60479900, 19030700, 11555507600) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_282_77_39 : statsWU 282 77 39 = (381420, 60919820, 19110520, 11679565040) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_283_77_39 : statsWU 283 77 39 = (382980, 61361300, 19190340, 11804503880) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_287_77_39 : statsWU 287 77 39 = (389220, 63142820, 19509620, 12313135640) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_288_77_39 : statsWU 288 77 39 = (390780, 63592100, 19589440, 12442528280) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)

def baseRank_78_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1599 3236 4910) (quad 8179 11521 14934 19935)) (n (quad 25041 30249 37035 43955) (quad 51005 59620 68395 77325))) (n (n (quad 87804 98466 109305 121674) (quad 134246 147014 161290 175786)) (n (quad 190494 206685 223110 239760) (quad 257865 276215 294800 314809)))) (n (n (n (quad 335071 355575 377469 399621) (quad 422019 445770 469781 494039)) (n (quad 519610 545441 571519 598870) (quad 626481 654339 683430 712781))) (n (n (quad 742379 773170 804221 835519) (quad 867970 900681 933639 967710)) (n (quad 1002041 1036619 1072270 1108181) (quad 1144339 1181530 1218981 1256679))))) (n (n (n (n (quad 1295370 1334321 1373519 1413670) (quad 1454081 1494739 1536310 1578141)) (n (quad 1620219 1663170 1706381 1749839) (quad 1794130 1838681 1883479 1929070))) (n (n (quad 1974921 2021019 2067870 2114981) (quad 2162339 2210410 2258741 2307319)) (n (quad 2356570 2406081 2455839 2506230) (quad 2556881 2607779 2659270 2711021)))) (n (n (n (quad 2763019 2815570 2868381 2921439) (quad 2975010 3028841 3082919 3137470)) (n (quad 3192281 3247339 3302830 3358581) (quad 3414579 3470970 3527621 3584519))) (n (n (quad 3641770 3699281 3757039 3815110) (quad 3873441 3932019 3990870 4049981)) (n (quad 4109339 4168931 4228745 4288769) (quad 4348991 4409400 4469985 4530735)))))) (n (n (n (n (n (quad 4591640 4652690 4713875 4775186) (quad 4836614 4898150 4959786 5021514)) (n (quad 5083326 5145215 5207174 5269196) (quad 5331275 5393405 5455580 5517795))) (n (n (quad 5580045 5642325 5704631 5766959) (quad 5829305 5891666 5954039 6016421)) (n (quad 6078810 6141204 6203601 6266000) (quad 6328400 6390800 6453200 6515600)))) (quadraticTree 5 6578000 62400 0)) (quadraticTree 6 8574800 62400 0))) (quadraticTree 8 12568400 62400 0)) (quadraticTree 9 28542800 62400 0))
def tailRank_78_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49559 54281 59330) (quad 64719 70461 76570 83059))) (n (n (quad 89941 97230 104939 113081) (quad 121670 130719 140241 150250)) (n (quad 160759 171781 183330 195419) (quad 208061 221270 235059 249441))))) (n (n (n (n (quad 264430 280039 296281 313170) (quad 330719 348941 367850 387459)) (n (quad 407781 428830 450619 473161) (quad 496470 520559 545441 571130))) (n (n (quad 597639 624981 653170 682219) (quad 712141 742950 774659 807281)) (n (quad 840830 875319 910761 947170) (quad 984559 1022941 1062330 1102739)))) (n (n (n (quad 1144181 1186670 1230219 1274841) (quad 1320550 1367359 1415281 1464330)) (n (quad 1514519 1565861 1618370 1672059) (quad 1726941 1783030 1840339 1898881))) (n (n (quad 1958670 2019719 2082041 2145650) (quad 2210559 2276781 2344330 2413219)) (n (quad 2483461 2555069 2628055 2702431) (quad 2778209 2855400 2934015 3014065)))))) (n (n (n (n (n (quad 3095560 3178510 3262925 3348814) (quad 3436186 3525050 3615414 3707286)) (n (quad 3800674 3895585 3992026 4090004) (quad 4189525 4290595 4393220 4497405))) (n (n (quad 4603155 4710475 4819369 4929841) (quad 5041895 5155534 5270761 5387579)) (n (quad 5505990 5625996 5747599 5870800) (quad 5995600 6122000 6250000 6379600)))) (quadraticTree 5 6510800 132800 1600)) (quadraticTree 6 11554000 184000 1600))) (quadraticTree 8 26555600 286400 1600)) (quadraticTree 9 152098000 696000 1600))
theorem rank_eq_78_42 : buildWUTables 78 42 = (baseRank_78_42, tailRank_78_42) := by
  decide +kernel
private theorem baseStats_78_42 : tailBase 78 42 = (62400, 3406000, 2808260, 201401200) := by decide +kernel
private theorem plateStats_78_42 : tailPlate 78 42 = (1600, 82940) := by decide +kernel
theorem groupStats_243_78_42 : statsWU 243 78 42 = (328000, 46034800, 16576300, 7653207600) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_244_78_42 : statsWU 244 78 42 = (329600, 46425200, 16659240, 7748465200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_245_78_42 : statsWU 245 78 42 = (331200, 46817200, 16742180, 7844505200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_246_78_42 : statsWU 246 78 42 = (332800, 47210800, 16825120, 7941330800) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_247_78_42 : statsWU 247 78 42 = (334400, 47606000, 16908060, 8038945200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_248_78_42 : statsWU 248 78 42 = (336000, 48002800, 16991000, 8137351600) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_249_78_42 : statsWU 249 78 42 = (337600, 48401200, 17073940, 8236553200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_250_78_42 : statsWU 250 78 42 = (339200, 48801200, 17156880, 8336553200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_251_78_42 : statsWU 251 78 42 = (340800, 49202800, 17239820, 8437354800) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_252_78_42 : statsWU 252 78 42 = (342400, 49606000, 17322760, 8538961200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_253_78_42 : statsWU 253 78 42 = (344000, 50010800, 17405700, 8641375600) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_254_78_42 : statsWU 254 78 42 = (345600, 50417200, 17488640, 8744601200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_255_78_42 : statsWU 255 78 42 = (347200, 50825200, 17571580, 8848641200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_256_78_42 : statsWU 256 78 42 = (348800, 51234800, 17654520, 8953498800) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_257_78_42 : statsWU 257 78 42 = (350400, 51646000, 17737460, 9059177200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_258_78_42 : statsWU 258 78 42 = (352000, 52058800, 17820400, 9165679600) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_259_78_42 : statsWU 259 78 42 = (353600, 52473200, 17903340, 9273009200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_260_78_42 : statsWU 260 78 42 = (355200, 52889200, 17986280, 9381169200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_261_78_42 : statsWU 261 78 42 = (356800, 53306800, 18069220, 9490162800) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_262_78_42 : statsWU 262 78 42 = (358400, 53726000, 18152160, 9599993200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_263_78_42 : statsWU 263 78 42 = (360000, 54146800, 18235100, 9710663600) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_266_78_42 : statsWU 266 78 42 = (364800, 55418800, 18483920, 10047746800) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_267_78_42 : statsWU 267 78 42 = (366400, 55846000, 18566860, 10161809200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_268_78_42 : statsWU 268 78 42 = (368000, 56274800, 18649800, 10276727600) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_269_78_42 : statsWU 269 78 42 = (369600, 56705200, 18732740, 10392505200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_270_78_42 : statsWU 270 78 42 = (371200, 57137200, 18815680, 10509145200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_271_78_42 : statsWU 271 78 42 = (372800, 57570800, 18898620, 10626650800) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_272_78_42 : statsWU 272 78 42 = (374400, 58006000, 18981560, 10745025200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_273_78_42 : statsWU 273 78 42 = (376000, 58442800, 19064500, 10864271600) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_274_78_42 : statsWU 274 78 42 = (377600, 58881200, 19147440, 10984393200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_275_78_42 : statsWU 275 78 42 = (379200, 59321200, 19230380, 11105393200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_276_78_42 : statsWU 276 78 42 = (380800, 59762800, 19313320, 11227274800) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_277_78_42 : statsWU 277 78 42 = (382400, 60206000, 19396260, 11350041200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_278_78_42 : statsWU 278 78 42 = (384000, 60650800, 19479200, 11473695600) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_279_78_42 : statsWU 279 78 42 = (385600, 61097200, 19562140, 11598241200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_280_78_42 : statsWU 280 78 42 = (387200, 61545200, 19645080, 11723681200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_281_78_42 : statsWU 281 78 42 = (388800, 61994800, 19728020, 11850018800) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_282_78_42 : statsWU 282 78 42 = (390400, 62446000, 19810960, 11977257200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_283_78_42 : statsWU 283 78 42 = (392000, 62898800, 19893900, 12105399600) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_284_78_42 : statsWU 284 78 42 = (393600, 63353200, 19976840, 12234449200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_285_78_42 : statsWU 285 78 42 = (395200, 63809200, 20059780, 12364409200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_286_78_42 : statsWU 286 78 42 = (396800, 64266800, 20142720, 12495282800) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)

def baseRank_95_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2339 4721 7152) (quad 11912 16761 21700 28960)) (n (quad 36348 43868 53695 63689) (quad 73852 86307 98964 111825))) (n (n (quad 126960 142329 157934 175792) (quad 193913 212299 232914 253818)) (n (quad 275013 298410 322119 346142) (quad 372337 398864 425725 454725)))) (n (n (n (quad 484074 513774 545577 577743) (quad 610274 644869 679838 715183)) (n (quad 752550 790299 828432 868542) (quad 909039 949925 992741 1035947))) (n (n (quad 1079547 1125028 1170903 1217174) (quad 1265279 1313778 1362678 1413360)) (n (quad 1464440 1515920 1569135 1622745) (quad 1676760 1732456 1788551 1845049))))) (n (n (n (n (quad 1903181 1961709 2020645 2081161) (quad 2142077 2203399 2266254 2329506)) (n (quad 2393169 2458311 2523854 2589806) (quad 2657190 2724972 2793168 2862742))) (n (n (quad 2932718 3003106 3074825 3146943) (quad 3219478 3293290 3367505 3442135)) (n (quad 3517995 3594255 3670935 3748791) (quad 3827051 3905729 3985536 4065744)))) (n (n (n (quad 4146375 4228081 4310192 4392724) (quad 4476284 4560246 4644634 4729996)) (n (quad 4815764 4901956 4989075 5076597) (quad 5164548 5253372 5342603 5432261))) (n (n (quad 5522745 5613633 5704953 5797045) (quad 5889545 5982475 6076130 6170190)) (n (quad 6264685 6359851 6455426 6551434) (quad 6648066 6745104 6842580 6940626)))))) (n (n (n (n (n (quad 7039082 7137974 7237389 7337211) (quad 7437474 7538206 7639349 7740931)) (n (quad 7842935 7945348 8048153 8151379) (quad 8254967 8358946 8463300 8568015))) (n (n (quad 8673075 8778510 8884260 8990355) (quad 9096780 9203520 9310561 9417889)) (n (quad 9525490 9633351 9741459 9849801) (quad 9958365 10067139 10176111 10285270)))) (n (n (n (quad 10394605 10504105 10613760 10723560) (quad 10833495 10943556 11053734 11164020)) (n (quad 11274406 11384884 11495446 11606085) (quad 11716794 11827566 11938395 12049275))) (n (n (quad 12160200 12271165 12382165 12493195) (quad 12604251 12715329 12826425 12937536)) (n (quad 13048659 13159791 13270930 13382074) (quad 13493221 13604370 13715520 13826670))))) (quadraticTree 6 13937820 111150 0))) (quadraticTree 8 21051420 111150 0)) (quadraticTree 9 49505820 111150 0))
def tailRank_95_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76635 83161))) (n (n (quad 90092 97445 105234 113476) (quad 122185 131379 141071 151280)) (n (quad 162019 173307 185157 197589) (quad 210615 224255 238522 253435))))) (n (n (n (n (quad 269007 285258 302200 319853) (quad 338230 357350 377226 397878)) (n (quad 419318 441566 464635 488544) (quad 513306 538941 565461 592886))) (n (n (quad 621229 650509 680739 711939) (quad 744121 777305 811504 846737)) (n (quad 883017 920364 958790 998315) (quad 1038952 1080720 1123632 1167708)))) (n (n (n (quad 1212960 1259408 1307065 1355950) (quad 1406076 1457463 1510123 1564076)) (n (quad 1619335 1675919 1733841 1793121) (quad 1853771 1915811 1979254 2044119))) (n (n (quad 2110419 2178174 2247396 2318105) (quad 2390314 2464042 2539302 2616114)) (n (quad 2694490 2774450 2856007 2939180) (quad 3023982 3110433 3198545 3288338)))))) (n (n (n (n (n (quad 3379825 3473025 3567951 3664623) (quad 3763053 3863261 3965260 4069069)) (n (quad 4174701 4282175 4391504 4502706) (quad 4615795 4730788 4847699 4966545))) (n (n (quad 5087340 5210100 5334840 5461575) (quad 5590320 5721090 5853899 5988761)) (n (quad 6125690 6264699 6405801 6549009) (quad 6694335 6841791 6991389 7143140)))) (n (n (n (quad 7297055 7453145 7611420 7771890) (quad 7934565 8099454 8266566 8435910)) (n (quad 8607494 8781326 8957414 9135765) (quad 9316386 9499284 9684465 9871935))) (n (n (quad 10061700 10253765 10448135 10644815) (quad 10843809 11045121 11248755 11454714)) (n (quad 11663001 11873619 12086570 12301856) (quad 12519479 12739440 12961740 13186380))))) (quadraticTree 6 13413360 229320 2340))) (quadraticTree 8 32807280 379080 2340)) (quadraticTree 9 206229360 978120 2340))
theorem rank_eq_95_44 : buildWUTables 95 44 = (baseRank_95_44, tailRank_95_44) := by
  decide +kernel
private theorem baseStats_95_44 : tailBase 95 44 = (111150, 7402980, 6082110, 533934570) := by decide +kernel
private theorem plateStats_95_44 : tailPlate 95 44 = (2340, 147450) := by decide +kernel
theorem groupStats_333_95_44 : statsWU 333 95 44 = (670410, 127084620, 41322660, 28807883130) :=
  statsWU_of_cached (by decide) baseStats_95_44 plateStats_95_44 (by decide +kernel)

def baseRank_96_47 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2399 4844 7336) (quad 12222 17198 22265 29718)) (n (quad 37302 45018 55109 65369) (quad 75799 88590 101585 114785))) (n (n (quad 130329 146109 162126 180467) (quad 199073 217945 239118 260582)) (n (quad 282338 306369 330714 355374) (quad 382280 409520 437095 466884)))) (n (n (n (quad 497024 527516 560187 593223) (quad 626625 662168 698087 734383)) (n (quad 772779 811559 850724 891945) (quad 933555 975555 1019564 1063964))) (n (n (quad 1108756 1155508 1202651 1250188) (quad 1299634 1349472 1399704 1451796)) (n (quad 1504279 1557158 1611846 1666926) (quad 1722402 1779638 1837265 1895290))))) (n (n (n (n (quad 1955024 2015150 2075674 2137858) (quad 2200433 2263408 2327992 2392968)) (n (quad 2458344 2525280 2592607 2660336) (quad 2729574 2799204 2869236 2940728))) (n (n (quad 3012611 3084898 3158594 3232682) (quad 3307174 3383026 3459269 3535918)) (n (quad 3613876 3692226 3770982 3850998) (quad 3931405 4012220 4094244 4176660)))) (n (n (n (quad 4259484 4343468 4427843 4512628) (quad 4598522 4684808 4771504 4859260)) (n (quad 4947407 5035966 5125534 5215494) (quad 5305866 5397198 5488921 5581058))) (n (n (quad 5674104 5767542 5861394 5956106) (quad 6051209 6146728 6243056 6339776)) (n (quad 6436912 6534808 6633095 6731800) (quad 6831214 6931020 7031244 7132128)))))) (n (n (n (n (n (quad 7233403 7335098 7437402 7540098) (quad 7643214 7746890 7850957 7955446)) (n (quad 8060444 8165834 8271646 8377918) (quad 8484581 8591668 8699164 8807052))) (n (n (quad 8915364 9024036 9133100 9242540) (quad 9352340 9462485 9572960 9683750)) (n (quad 9794841 9906219 10017870 10129781) (quad 10241939 10354331 10466945 10579769)))) (n (n (n (quad 10692791 10806000 10919385 11032935) (quad 11146640 11260490 11374475 11488586)) (n (quad 11602814 11717150 11831586 11946114) (quad 12060726 12175415 12290174 12404996))) (n (n (quad 12519875 12634805 12749780 12864795) (quad 12979845 13094925 13210031 13325159)) (n (quad 13440305 13555466 13670639 13785821) (quad 13901010 14016204 14131401 14246600))))) (quadraticTree 6 14361800 115200 0))) (quadraticTree 8 21734600 115200 0)) (quadraticTree 9 51225800 115200 0))
def tailRank_96_47 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97460 105261 113518) (quad 122249 131469 141195 151443)) (n (quad 162230 173571 185484 197984) (quad 211088 224812 239173 254186))))) (n (n (n (n (quad 269869 286237 303307 321095) (quad 339618 358891 378932 399756)) (n (quad 421380 443820 467093 491214) (quad 516201 542069 568835 596515))) (n (n (quad 625126 654683 685204 716704) (quad 749200 782708 817245 852826)) (n (quad 889469 927189 966003 1005927) (quad 1046978 1089171 1132524 1177052)))) (n (n (n (quad 1222772 1269700 1317853 1367246) (quad 1417897 1469821 1523035 1577555)) (n (quad 1633398 1690579 1749116 1809024) (quad 1870320 1933020 1997141 2062698))) (n (n (quad 2129709 2198189 2268155 2339623) (quad 2412610 2487131 2563204 2640844)) (n (quad 2720068 2800892 2883333 2967406) (quad 3053129 3140517 3229587 3320355)))))) (n (n (n (n (n (quad 3412838 3507051 3603012 3700736) (quad 3800240 3901540 4004653 4109594)) (n (quad 4216381 4325029 4435555 4547975) (quad 4662306 4778563 4896764 5016924))) (n (n (quad 5139060 5263188 5389324 5517484) (quad 5647684 5779939 5914264 6050674)) (n (quad 6189183 6329805 6472554 6617443) (quad 6764485 6913693 7065079 7218655)))) (n (n (n (quad 7374433 7532424 7692639 7855089) (quad 8019784 8186734 8355949 8527438)) (n (quad 8701210 8877274 9055638 9236310) (quad 9419298 9604609 9792250 9982228))) (n (n (quad 10174549 10369219 10566244 10765629) (quad 10967379 11171499 11377993 11586865)) (n (quad 11798119 12011758 12227785 12446203) (quad 12667014 12890220 13115823 13343824))))) (quadraticTree 6 13574224 232800 2400))) (quadraticTree 8 33311824 386400 2400)) (quadraticTree 9 210566224 1000800 2400))
theorem rank_eq_96_47 : buildWUTables 96 47 = (baseRank_96_47, tailRank_96_47) := by
  decide +kernel
private theorem baseStats_96_47 : tailBase 96 47 = (115200, 7756600, 6392048, 565421000) := by decide +kernel
private theorem plateStats_96_47 : tailPlate 96 47 = (2400, 153176) := by decide +kernel
theorem groupStats_244_96_47 : statsWU 244 96 47 = (472800, 68548600, 29215272, 11561621000) :=
  statsWU_of_cached (by decide) baseStats_96_47 plateStats_96_47 (by decide +kernel)
theorem groupStats_259_96_47 : statsWU 259 96 47 = (508800, 77620600, 31512912, 13848437000) :=
  statsWU_of_cached (by decide) baseStats_96_47 plateStats_96_47 (by decide +kernel)
theorem groupStats_277_96_47 : statsWU 277 96 47 = (552000, 89219800, 34270080, 16963985000) :=
  statsWU_of_cached (by decide) baseStats_96_47 plateStats_96_47 (by decide +kernel)
theorem groupStats_278_96_47 : statsWU 278 96 47 = (554400, 89887000, 34423256, 17149466600) :=
  statsWU_of_cached (by decide) baseStats_96_47 plateStats_96_47 (by decide +kernel)
theorem groupStats_279_96_47 : statsWU 279 96 47 = (556800, 90556600, 34576432, 17336285000) :=
  statsWU_of_cached (by decide) baseStats_96_47 plateStats_96_47 (by decide +kernel)
theorem groupStats_280_96_47 : statsWU 280 96 47 = (559200, 91228600, 34729608, 17524445000) :=
  statsWU_of_cached (by decide) baseStats_96_47 plateStats_96_47 (by decide +kernel)

def baseRank_97_50 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2449 4945 7488) (quad 12476 17555 22725 30333)) (n (quad 38073 45945 56245 66715) (quad 77355 90410 103670 117135))) (n (n (quad 132999 149100 165438 184156) (quad 203140 222390 243998 265898)) (n (quad 288090 312615 337455 362610) (quad 390070 417865 445995 476399)))) (n (n (n (quad 507155 538263 571611 605325) (quad 639405 675688 712348 749385)) (n (quad 788585 828170 868140 910230) (quad 952710 995580 1040524 1085860))) (n (n (quad 1131588 1179341 1227486 1276023) (quad 1326536 1377440 1428737 1481960)) (n (quad 1535574 1589581 1645465 1701739) (quad 1758407 1816902 1875787 1935066))))) (n (n (n (n (quad 1996123 2057569 2119410 2182979) (quad 2246937 2311290 2377322 2443742)) (n (quad 2510558 2579003 2647836 2717065) (quad 2787874 2859070 2930663 3003786))) (n (n (quad 3077296 3151203 3226591 3302365) (quad 3378537 3456140 3534129 3612516)) (n (quad 3692285 3772439 3852992 3934877) (quad 4017147 4099816 4183768 4268104)))) (n (n (n (quad 4352840 4438809 4525162 4611915) (quad 4699852 4788172 4876893 4966748)) (n (quad 5056986 5147625 5239349 5331455) (quad 5423963 5517506 5611431 5705758))) (n (n (quad 5801071 5896765 5992862 6089895) (quad 6187309 6285126 6383830 6482914)) (n (quad 6582402 6682727 6783432 6884541) (quad 6986438 7088714 7191395 7294814)))))) (n (n (n (n (n (quad 7398612 7502815 7607707 7712977) (quad 7818653 7924968 8031661 8138760)) (n (quad 8246449 8354515 8462988 8572001) (quad 8681391 8791188 8901476 9012140))) (n (n (quad 9123212 9234725 9346614 9458911) (quad 9571600 9684665 9798090 9911860)) (n (quad 10025960 10140375 10255091 10370094) (quad 10485370 10600906 10716689 10832706)))) (n (n (n (quad 10948945 11065394 11182041 11298875) (quad 11415885 11533060 11650390 11767865)) (n (quad 11885475 12003211 12121064 12239025) (quad 12357086 12475239 12593476 12711790))) (n (n (quad 12830174 12948621 13067125 13185680) (quad 13304280 13422920 13541595 13660300)) (n (quad 13779031 13897784 14016555 14135341) (quad 14254139 14372946 14491760 14610579))))) (n (n (n (n (quad 14729401 14848225 14967050 15085875) (quad 15204700 15323525 15442350 15561175)) (n (quad 15680000 15798825 15917650 16036475) (quad 16155300 16274125 16392950 16511775))) (quadraticTree 4 16630600 118825 0)) (quadraticTree 5 18531800 118825 0)))) (quadraticTree 8 22334200 118825 0)) (quadraticTree 9 52753400 118825 0))
def tailRank_97_50 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105263 113523) (quad 122257 131482 141214 151470)) (n (quad 162266 173619 185545 198061) (quad 211183 224928 239312 254352))))) (n (n (n (n (quad 270064 286465 303571 321399) (quad 339965 359286 379378 400258)) (n (quad 421942 444447 467789 491985) (quad 517051 543004 569860 597636))) (n (n (quad 626348 656013 686647 718267) (quad 750889 784530 819206 854934)) (n (quad 891730 929611 968593 1008693) (quad 1049927 1092312 1135864 1180600)))) (n (n (n (quad 1226536 1273689 1322075 1371711) (quad 1422613 1474798 1528282 1583082)) (n (quad 1639214 1696695 1755541 1815769) (quad 1877395 1940436 2004908 2070828))) (n (n (quad 2138212 2207077 2277439 2349315) (quad 2422721 2497674 2574190 2652286)) (n (quad 2731978 2813283 2896217 2980797) (quad 3067039 3154960 3244576 3335904)))))) (n (n (n (n (n (quad 3428960 3523761 3620323 3718663) (quad 3818797 3920742 4024514 4130130)) (n (quad 4237606 4346959 4458205 4571361) (quad 4686443 4803468 4922452 5043412))) (n (n (quad 5166364 5291325 5418311 5547339) (quad 5678425 5811585 5946835 6084190)) (n (quad 6223665 6365275 6509034 6654956) (quad 6803055 6953344 7105836 7260544)))) (n (n (n (quad 7417480 7576656 7738084 7901775) (quad 8067740 8235990 8406535 8579385)) (n (quad 8754550 8932039 9111861 9294025) (quad 9478539 9665411 9854649 10046260))) (n (n (quad 10240251 10436629 10635400 10836570) (quad 11040145 11246130 11454530 11665350)) (n (quad 11878594 12094266 12312370 12532909) (quad 12755886 12981304 13209165 13439471))))) (n (n (n (n (quad 13672224 13907425 14145075 14385175) (quad 14627725 14872725 15120175 15370075)) (n (quad 15622425 15877225 16134475 16394175) (quad 16656325 16920925 17187975 17457475))) (quadraticTree 4 17729425 274400 2450)) (quadraticTree 5 22413825 313600 2450)))) (quadraticTree 8 33664225 392000 2450)) (quadraticTree 9 213984225 1019200 2450))
theorem rank_eq_97_50 : buildWUTables 97 50 = (baseRank_97_50, tailRank_97_50) := by
  decide +kernel
private theorem baseStats_97_50 : tailBase 97 50 = (118825, 8085000, 6664000, 595546000) := by decide +kernel
private theorem plateStats_97_50 : tailPlate 97 50 = (2450, 158025) := by decide +kernel
theorem groupStats_315_97_50 : statsWU 315 97 50 = (655375, 118614300, 41271475, 25508993300) :=
  statsWU_of_cached (by decide) baseStats_97_50 plateStats_97_50 (by decide +kernel)

def baseRank_114_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3338 6727 10176) (quad 16950 23832 30823 41131)) (n (quad 51594 62219 76144 90274) (quad 104611 122233 140103 158226))) (n (n (quad 179613 201291 223263 248477) (quad 274021 299898 328992 358452)) (n (quad 388281 421299 454716 488535) (quad 525512 562918 600756 641718)))) (n (n (n (quad 683136 725013 769977 815421) (quad 861348 910322 959797 1009776)) (n (quad 1062759 1116261 1170285 1227267) (quad 1284783 1342836 1403798 1465306))) (n (n (quad 1527363 1592277 1657746 1723773) (quad 1792602 1861992 1931947 2004647)) (n (quad 2077914 2151751 2228277 2305373) (quad 2383046 2463348 2544226 2625683))))) (n (n (n (n (quad 2709713 2794319 2879511 2967213) (quad 3055497 3144366 3235689 3327591)) (n (quad 3420085 3514967 3610434 3706490) (quad 3804878 3903847 4003412 4105243))) (n (n (quad 4207661 4310672 4415893 4521697) (quad 4628101 4736649 4845786 4955520)) (n (quad 5067342 5179749 5292760 5407793) (quad 5523417 5639642 5757833 5876611)))) (n (n (n (quad 5995997 6117283 6239162 6361646) (quad 6485974 6610891 6736420 6863727)) (n (quad 6991629 7120140 7250373 7381197) (quad 7512637 7645733 7779426 7913732))) (n (n (quad 8049638 8186137 8323256 8461909) (quad 8601161 8741030 8882377 9024319)) (n (quad 9166885 9310863 9455442 9600642) (quad 9747198 9894351 10042132 10191203)))))) (n (n (n (n (n (quad 10340877 10491176 10642709 10794841) (quad 10947605 11101537 11256074 11411240)) (n (quad 11567518 11724397 11881912 12040473) (quad 12199641 12359442 12520233 12681627))) (n (n (quad 12843661 13006619 13170186 13334390) (quad 13499462 13665139 13831460 13998583)) (n (quad 14166317 14334692 14503813 14673541) (quad 14843917 15014973 15186642 15358956)))) (n (n (n (quad 15531894 15705442 15879579 16054338) (quad 16229651 16405551 16582018 16759037)) (n (quad 16936588 17114705 17293319 17472464) (quad 17652121 17832274 18012904 18194046))) (n (n (quad 18375630 18557691 18740211 18923173) (quad 19106560 19290355 19474542 19659105)) (n (quad 19844028 20029296 20214894 20400807) (quad 20587021 20773522 20960296 21147330))))) (n (n (n (n (quad 21334611 21522126 21709863 21897810) (quad 22085955 22274287 22462795 22651468)) (n (quad 22840296 23029269 23218377 23407611) (quad 23596962 23786421 23975980 24165631))) (n (n (quad 24355366 24545178 24735060 24925005) (quad 25115007 25305060 25495158 25685296)) (n (quad 25875469 26065672 26255901 26446152) (quad 26636421 26826705 27017001 27207306)))) (n (n (n (quad 27397618 27587935 27778255 27968577) (quad 28158900 28349223 28539546 28729869)) (n (quad 28920192 29110515 29300838 29491161) (quad 29681484 29871807 30062130 30252453))) (quadraticTree 4 30442776 190323 0))))) (quadraticTree 8 33487944 190323 0)) (quadraticTree 9 82210632 190323 0))
def tailRank_114_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141245 151522)) (n (quad 162347 173739 185715 198295) (quad 211495 225336 239834 255010))))) (n (n (n (n (quad 270880 287466 304783 322854) (quad 341694 361326 381765 403035)) (n (quad 425150 448135 472004 496781) (quad 522481 549128 576736 605330))) (n (n (quad 634924 665542 697199 729919) (quad 763716 798615 834630 871785)) (n (quad 910095 949584 990266 1032166) (quad 1075298 1119686 1165345 1212299)))) (n (n (n (quad 1260562 1310159 1361104 1413421) (quad 1467125 1522240 1578780 1636770)) (n (quad 1696224 1757166 1819611 1883583) (quad 1949096 2016175 2084834 2155097))) (n (n (quad 2226979 2300504 2375686 2452550) (quad 2531110 2611390 2693405 2777179)) (n (quad 2862726 2950071 3039228 3130221) (quad 3223065 3317784 3414392 3512914)))))) (n (n (n (n (n (quad 3613364 3715766 3820135 3926495) (quad 4034860 4145255 4257694 4372201)) (n (quad 4488791 4607488 4728306 4851270) (quad 4976394 5103702 5233209 5364939))) (n (n (quad 5498906 5635135 5773640 5914445) (quad 6057565 6203024 6350836 6501026)) (n (quad 6653608 6808606 6966035 7125919) (quad 7288272 7453119 7620474 7790361)))) (n (n (n (quad 7962795 8137799 8315388 8495585) (quad 8678405 8863870 9051996 9242804)) (n (quad 9436310 9632535 9831495 10033210) (quad 10237697 10444975 10655061 10867974))) (n (n (quad 11083731 11302350 11523849 11748245) (quad 11975555 12205796 12438984 12675135)) (n (quad 12914265 13156389 13401522 13649679) (quad 13900874 14155121 14412434 14672826))))) (n (n (n (n (quad 14936310 15202899 15472605 15745440) (quad 16021416 16300544 16582835 16868300)) (n (quad 17156949 17448792 17743839 18042099) (quad 18343581 18648294 18956246 19267445))) (n (n (quad 19581899 19899615 20220600 20544861) (quad 20872404 21203235 21537360 21874784)) (n (quad 22215512 22559549 22906899 23257566) (quad 23611554 23968866 24329505 24693474)))) (n (n (n (quad 25060775 25431410 25805381 26182689) (quad 26563335 26947320 27334644 27725307)) (n (quad 28119309 28516650 28917330 29321349) (quad 29728707 30139404 30553440 30970815))) (quadraticTree 4 31391529 424053 3339))))) (quadraticTree 8 38577057 477477 3339)) (quadraticTree 9 269796129 1332261 3339))
theorem rank_eq_114_52 : buildWUTables 114 52 = (baseRank_114_52, tailRank_114_52) := by
  decide +kernel
private theorem baseStats_114_52 : tailBase 114 52 = (190323, 15234744, 12497559, 1320071424) := by decide +kernel
private theorem plateStats_114_52 : tailPlate 114 52 = (3339, 252333) := by decide +kernel
theorem groupStats_306_114_52 : statsWU 306 114 52 = (834750, 150564414, 61197828, 31739603532) :=
  statsWU_of_cached (by decide) baseStats_114_52 plateStats_114_52 (by decide +kernel)
theorem groupStats_307_114_52 : statsWU 307 114 52 = (838089, 151589487, 61450161, 32054300943) :=
  statsWU_of_cached (by decide) baseStats_114_52 plateStats_114_52 (by decide +kernel)
theorem groupStats_308_114_52 : statsWU 308 114 52 = (841428, 152617899, 61702494, 32371051839) :=
  statsWU_of_cached (by decide) baseStats_114_52 plateStats_114_52 (by decide +kernel)
theorem groupStats_309_114_52 : statsWU 309 114 52 = (844767, 153649650, 61954827, 32689862898) :=
  statsWU_of_cached (by decide) baseStats_114_52 plateStats_114_52 (by decide +kernel)
theorem groupStats_310_114_52 : statsWU 310 114 52 = (848106, 154684740, 62207160, 33010740798) :=
  statsWU_of_cached (by decide) baseStats_114_52 plateStats_114_52 (by decide +kernel)

def baseRank_116_58 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3480 7017 10610) (quad 17679 24859 32148 42906)) (n (quad 53826 64905 79443 94191) (quad 109145 127545 146200 165105))) (n (n (quad 187440 210072 232995 259329) (quad 285999 312998 343386 374146)) (n (quad 405270 439758 474651 509940) (quad 548565 587625 627110 669900)))) (n (n (n (quad 713152 756855 803829 851289) (quad 899223 950391 1002066 1054235)) (n (quad 1109598 1165486 1221885 1281435) (quad 1341525 1402140 1465860 1530132))) (n (n (quad 1594940 1662804 1731229 1800198) (quad 1872171 1944711 2017800 2093838)) (n (quad 2170446 2247605 2327655 2408275) (quad 2489446 2573449 2658022 2743146))))) (n (n (n (n (quad 2831043 2919510 3008528 3100260) (quad 3192562 3285415 3380923 3477001)) (n (quad 3573630 3672855 3772650 3872996) (quad 3975879 4079332 4183336 4289818))) (n (n (quad 4396870 4504473 4614495 4725087) (quad 4836230 4949733 5063806 5178430)) (n (quad 5295355 5412850 5530896 5651184) (quad 5772042 5893451 6017043 6141205)))) (n (n (n (quad 6265918 6392755 6520162 6648120) (quad 6778143 6908736 7039880 7173030)) (n (quad 7306750 7441021 7577239 7714027) (quad 7851366 7990593 8130390 8270738))) (n (n (quad 8412915 8555662 8698960 8844028) (quad 8989666 9135855 9283755 9432225)) (n (quad 9581246 9731919 9883162 10034956) (quad 10188343 10342300 10496808 10652850)))))) (n (n (n (n (n (quad 10809462 10966625 11125263 11284471) (quad 11444230 11605405 11767150 11929446)) (n (quad 12093099 12257322 12422096 12588168) (quad 12754810 12922003 13090435 13259437))) (n (n (quad 13428990 13599723 13771026 13942880) (quad 14115855 14289400 14463496 14638654)) (n (quad 14814382 14990661 15167943 15345795) (quad 15524198 15703545 15883462 16063930)))) (n (n (n (quad 16245283 16427206 16609680 16792980) (quad 16976850 17161271 17346459 17532217)) (n (quad 17718526 17905543 18093130 18281268) (quad 18470055 18659412 18849320 19039818))) (n (n (quad 19230886 19422505 19614656 19807320) (quad 20000479 20194115 20388210 20582747)) (n (quad 20777709 20973079 21168841 21364979) (quad 21561477 21758320 21955493 22152981))))) (n (n (n (n (quad 22350770 22548846 22747195 22945804) (quad 23144660 23343750 23543062 23742584)) (n (quad 23942304 24142211 24342294 24542542) (quad 24742945 24943493 25144176 25344985))) (n (n (quad 25545911 25746945 25948079 26149305) (quad 26350615 26552002 26753459 26954979)) (n (quad 27156556 27358184 27559857 27761570) (quad 27963318 28165096 28366900 28568726)))) (n (n (n (quad 28770570 28972429 29174300 29376180) (quad 29578067 29779959 29981854 30183751)) (n (quad 30385649 30587547 30789445 30991343) (quad 31193241 31395139 31597037 31798935))) (quadraticTree 4 32000833 201898 0))))) (quadraticTree 8 35231201 201898 0)) (quadraticTree 9 86917089 201898 0))
def tailRank_116_58 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211574 225452 239999 255234))))) (n (n (n (n (quad 271177 287848 305266 323451) (quad 342423 362201 382805 404255)) (n (quad 426570 449770 473875 498904) (quad 524877 551814 579734 608657))) (n (n (quad 638603 669591 701641 734773) (quad 769006 804360 840855 878510)) (n (quad 917345 957380 998634 1041127) (quad 1084879 1129909 1176237 1223883)))) (n (n (n (quad 1272866 1323206 1374923 1428036) (quad 1482565 1538530 1595950 1654845)) (n (quad 1715235 1777139 1840577 1905569) (quad 1972134 2040292 2110063 2181466))) (n (n (quad 2254521 2329248 2405666 2483795) (quad 2563655 2645265 2728645 2813815)) (n (quad 2900794 2989602 3080259 3172784) (quad 3267197 3363518 3461766 3561961)))))) (n (n (n (n (n (quad 3664123 3768271 3874425 3982605) (quad 4092830 4205120 4319495 4435974)) (n (quad 4554577 4675324 4798234 4923327) (quad 5050623 5180141 5311901 5445923))) (n (n (quad 5582226 5720830 5861755 6005020) (quad 6150645 6298650 6449054 6601877)) (n (quad 6757139 6914859 7075057 7237753) (quad 7402966 7570716 7741023 7913906)))) (n (n (n (quad 8089385 8267480 8448210 8631595) (quad 8817655 9006409 9197877 9392079)) (n (quad 9589034 9788762 9991283 10196616) (quad 10404781 10615798 10829686 11046465))) (n (n (quad 11266155 11488775 11714344 11942881) (quad 12174404 12408931 12646480 12887068)) (n (quad 13130712 13377429 13627235 13880146) (quad 14136178 14395346 14657665 14923150))))) (n (n (n (n (quad 15191815 15463674 15738741 16017029) (quad 16298551 16583320 16871348 17162647)) (n (quad 17457229 17755105 18056286 18360783) (quad 18668606 18979765 19294270 19612130))) (n (n (quad 19933354 20257951 20585929 20917296) (quad 21252060 21590228 21931807 22276804)) (n (quad 22625225 22977076 23332363 23691091) (quad 24053265 24418890 24787970 25160509)))) (n (n (n (quad 25536511 25915979 26298916 26685325) (quad 27075208 27468567 27865404 28265720)) (n (quad 28669516 29076793 29487551 29901790) (quad 30319510 30740711 31165393 31593556))) (quadraticTree 4 32025200 435125 3481))))) (quadraticTree 8 39404920 490821 3481)) (quadraticTree 9 278674936 1381957 3481))
theorem rank_eq_116_58 : buildWUTables 116 58 = (baseRank_116_58, tailRank_116_58) := by
  decide +kernel
private theorem baseStats_116_58 : tailBase 116 58 = (201898, 16454687, 13561386, 1451141875) := by decide +kernel
private theorem plateStats_116_58 : tailPlate 116 58 = (3481, 268627) := by decide +kernel
theorem groupStats_373_116_58 : statsWU 373 116 58 = (1099996, 236039648, 82867152, 60121339604) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_383_116_58 : statsWU 383 116 58 = (1134806, 249215233, 85553422, 65108585709) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)

end Koala7000.Anchor25QCert
