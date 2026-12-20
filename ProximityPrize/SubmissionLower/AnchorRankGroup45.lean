import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_54_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 779 1582 2412) (quad 4014 5664 7363 9826)) (n (quad 12357 14957 18310 21748) (quad 25272 29535 33897 38359))) (n (n (quad 43543 48837 54242 60349) (quad 66574 72918 79941 87087)) (n (quad 94357 102280 110328 118503) (quad 127303 136230 145285 154938)))) (n (n (n (quad 164717 174627 185104 195709) (quad 206444 217719 229120 240654)) (n (quad 252697 264868 277171 289956) (quad 302867 315913 329410 343035))) (n (n (quad 356794 370977 385286 399732) (quad 414571 429538 444641 460110)) (n (quad 475705 491439 507508 523705) (quad 540040 556683 573452 590362))))) (n (n (n (n (quad 607549 624864 642319 660024) (quad 677855 695829 714022 732343)) (n (quad 750806 769461 788242 807168) (quad 826255 845470 864829 884322))) (n (n (quad 903942 923679 943550 963521) (quad 983609 1003805 1024101 1044489)) (n (quad 1064961 1085510 1106129 1126811) (quad 1147550 1168340 1189175 1210050)))) (n (n (n (quad 1230960 1251900 1272866 1293854) (quad 1314860 1335881 1356914 1377956)) (n (quad 1399005 1420059 1441116 1462175) (quad 1483235 1504295 1525355 1546415))) (quadraticTree 4 1567475 21060 0)))) (quadraticTree 7 1904435 21060 0)) (quadraticTree 8 4600115 21060 0)) (quadraticTree 9 9991475 21060 0))
def tailRank_54_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10439) (quad 11932 13577 15384 17361)))) (n (n (n (quad 19519 21865 24411 27164) (quad 30135 33332 36766 40444)) (n (quad 44378 48575 53046 57799) (quad 62845 68191 73849 79826))) (n (n (quad 86133 92778 99772 107122) (quad 114840 122933 131412 140285)) (n (quad 149563 159253 169367 179912) (quad 190899 202336 214234 226600))))) (n (n (n (n (quad 239446 252779 266610 280947) (quad 295801 311179 327093 343550)) (n (quad 360561 378134 396280 415006) (quad 434324 454241 474768 495913))) (n (n (quad 517686 540095 563150 586859) (quad 611231 636275 661999 688411)) (n (quad 715519 743330 771851 801089) (quad 831050 861740 893165 925330)))) (n (n (n (quad 958240 991900 1026314 1061486) (quad 1097420 1134119 1171586 1209824)) (n (quad 1248835 1288621 1329184 1370525) (quad 1412645 1455545 1499225 1543685))) (quadraticTree 4 1588925 46020 780)))) (quadraticTree 7 2418845 58500 780)) (quadraticTree 8 16246685 158340 780)) (quadraticTree 9 82240925 358020 780))
theorem rank_eq_54_25 : buildWUTables 54 25 = (baseRank_54_25, tailRank_54_25) := by
  decide +kernel
private theorem baseStats_54_25 : tailBase 54 25 = (21060, 791245, 650585, 32262425) := by decide +kernel
private theorem plateStats_54_25 : tailPlate 54 25 = (780, 27885) := by decide +kernel
theorem groupStats_181_54_25 : statsWU 181 54 25 = (120900, 12522445, 4219865, 1546984985) :=
  statsWU_of_cached (by decide) baseStats_54_25 plateStats_54_25 (by decide +kernel)
theorem groupStats_182_54_25 : statsWU 182 54 25 = (121680, 12664405, 4247750, 1572821705) :=
  statsWU_of_cached (by decide) baseStats_54_25 plateStats_54_25 (by decide +kernel)
theorem groupStats_183_54_25 : statsWU 183 54 25 = (122460, 12807145, 4275635, 1598943125) :=
  statsWU_of_cached (by decide) baseStats_54_25 plateStats_54_25 (by decide +kernel)
theorem groupStats_204_54_25 : statsWU 204 54 25 = (138840, 15984865, 4861220, 2216021405) :=
  statsWU_of_cached (by decide) baseStats_54_25 plateStats_54_25 (by decide +kernel)
theorem groupStats_209_54_25 : statsWU 209 54 25 = (142740, 16792165, 5000645, 2383140305) :=
  statsWU_of_cached (by decide) baseStats_54_25 plateStats_54_25 (by decide +kernel)
theorem groupStats_210_54_25 : statsWU 210 54 25 = (143520, 16955965, 5028530, 2417538305) :=
  statsWU_of_cached (by decide) baseStats_54_25 plateStats_54_25 (by decide +kernel)
theorem groupStats_211_54_25 : statsWU 211 54 25 = (144300, 17120545, 5056415, 2452264685) :=
  statsWU_of_cached (by decide) baseStats_54_25 plateStats_54_25 (by decide +kernel)

def baseRank_55_28 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 811 1648 2511) (quad 4181 5900 7668 10236)) (n (quad 12873 15579 19075 22657) (quad 26325 30770 35315 39960))) (n (n (quad 45366 50883 56511 62881) (quad 69370 75978 83306 90758)) (n (quad 98334 106605 115002 123525) (quad 132715 142031 151473 161554)))) (n (n (n (quad 171760 182093 193036 204104) (quad 215299 227076 238977 251006)) (n (quad 263588 276294 289128 302487) (quad 315969 329580 343687 357917))) (n (n (quad 372276 387103 402052 417131) (quad 432649 448289 464059 480240)) (n (quad 496542 512975 529790 546726) (quad 563793 581214 598755 616428))))) (n (n (n (n (quad 634426 652544 670794 689341) (quad 708007 726806 745873 765059)) (n (quad 784378 803937 823614 843425) (quad 863447 883587 903861 924318))) (n (n (quad 944892 965601 986464 1007444) (quad 1028559 1049800 1071158 1092624)) (n (quad 1114190 1135848 1157590 1179409) (quad 1201298 1223250 1245259 1267319)))) (n (n (n (quad 1289424 1311569 1333749 1355959) (quad 1378195 1400453 1422729 1445020)) (n (quad 1467323 1489635 1511954 1534278) (quad 1556605 1578934 1601264 1623594))) (quadraticTree 4 1645924 22330 0)))) (quadraticTree 7 2003204 22330 0)) (quadraticTree 8 4861444 22330 0)) (quadraticTree 9 10577924 22330 0))
def tailRank_55_28 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13584 15397 17383)))) (n (n (n (quad 19552 21913 24476 27250) (quad 30245 33470 36935 40649)) (n (quad 44622 48863 53382 58188) (quad 63291 68700 74425 80475))) (n (n (quad 86860 93589 100672 108118) (quad 115937 124138 132731 141725)) (n (quad 151130 160955 171210 181904) (quad 193047 204648 216717 229263))))) (n (n (n (n (quad 242296 255825 269860 284410) (quad 299485 315094 331247 347953)) (n (quad 365222 383063 401486 420500) (quad 440115 460340 481185 502659))) (n (n (quad 524772 547533 570952 595038) (quad 619801 645250 671394 698242)) (n (quad 725802 754082 783090 812833) (quad 843318 874552 906541 939291)))) (n (n (n (quad 972808 1007097 1042163 1078011) (quad 1114645 1152069 1190287 1229302)) (n (quad 1269117 1309735 1351158 1393388) (quad 1436427 1480276 1524936 1570408))) (quadraticTree 4 1616692 47096 812)))) (quadraticTree 7 2467668 60088 812)) (quadraticTree 8 16758868 164024 812)) (quadraticTree 9 85252692 371896 812))
theorem rank_eq_55_28 : buildWUTables 55 28 = (baseRank_55_28, tailRank_55_28) := by
  decide +kernel
private theorem baseStats_55_28 : tailBase 55 28 = (22330, 855036, 705222, 35520534) := by decide +kernel
private theorem plateStats_55_28 : tailPlate 55 28 = (812, 29638) := by decide +kernel
theorem groupStats_184_55_28 : statsWU 184 55 28 = (127890, 13469456, 4558162, 1691598594) :=
  statsWU_of_cached (by decide) baseStats_55_28 plateStats_55_28 (by decide +kernel)

def baseRank_73_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1393 2818 4281) (quad 7127 10040 13021 17377)) (n (quad 21828 26378 32289 38323) (quad 44482 51987 59639 67440))) (n (n (quad 76569 85866 95333 106107) (quad 117067 128215 140646 153278)) (n (quad 166113 180204 194508 209027) (quad 224772 240739 256930 274314)))) (n (n (n (quad 291926 309768 328767 347998) (quad 367463 388049 408869 429928)) (n (quad 452069 474448 497067 520732) (quad 544634 568781 593932 619324))) (n (n (quad 644959 671562 698403 725492) (quad 753506 781762 810264 839655)) (n (quad 869285 899166 929893 960863) (quad 992082 1024111 1056380 1088903))))) (n (n (n (n (quad 1122193 1155727 1189513 1224030) (quad 1258788 1293803 1329506 1365454)) (n (quad 1401657 1438512 1475609 1512966) (quad 1550932 1589144 1627614 1666657))) (n (n (quad 1705943 1745492 1785571 1825897) (quad 1866484 1907565 1948890 1990481)) (n (quad 2032523 2074813 2117367 2160336) (quad 2203550 2247033 2290888 2334992)))) (n (n (n (quad 2379363 2424070 2469023 2514248) (quad 2559766 2605534 2651572 2697867)) (n (quad 2744410 2791187 2838220 2885465) (quad 2932943 2980642 3028552 3076660))) (n (n (quad 3124989 3173494 3222197 3271087) (quad 3320153 3369384 3418770 3468301)) (n (quad 3517967 3567759 3617668 3667685) (quad 3717802 3768011 3818304 3868674)))))) (n (n (n (n (n (quad 3919114 3969617 4020177 4070788) (quad 4121444 4172140 4222871 4273632)) (n (quad 4324419 4375228 4426055 4476897) (quad 4527751 4578614 4629484 4680359))) (n (n (quad 4731237 4782117 4832998 4883879) (quad 4934760 4985641 5036522 5087403)) (n (quad 5138284 5189165 5240046 5290927) (quad 5341808 5392689 5443570 5494451)))) (quadraticTree 5 5545332 50881 0)) (quadraticTree 6 7173524 50881 0))) (quadraticTree 8 10429908 50881 0)) (quadraticTree 9 23455444 50881 0))
def tailRank_73_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27338) (quad 30378 33662 37203 41011)) (n (quad 45100 49480 54165 59165) (quad 64495 70164 76188 82576))) (n (n (quad 89344 96501 104063 112039) (quad 120445 129290 138590 148354)) (n (quad 158598 169331 180569 192321) (quad 204603 217424 230800 244740))))) (n (n (n (n (quad 259260 274369 290083 306411) (quad 323369 340966 359218 378134)) (n (quad 397730 418015 439005 460709) (quad 483143 506316 530244 554936))) (n (n (quad 580408 606669 633735 661615) (quad 690325 719874 750278 781546)) (n (quad 813694 846731 880673 915529) (quad 951315 988040 1025720 1064364)))) (n (n (n (quad 1103988 1144601 1186219 1228851) (quad 1272513 1317214 1362970 1409790)) (n (quad 1457689 1506677 1556768 1607972) (quad 1660303 1713771 1768389 1824168))) (n (n (quad 1881120 1939256 1998588 2059127) (quad 2120884 2183870 2248095 2313569)) (n (quad 2380302 2448303 2517581 2588145) (quad 2660003 2733163 2807633 2883420)))))) (n (n (n (n (n (quad 2960531 3038973 3118752 3199874) (quad 3282345 3366170 3451354 3537902)) (n (quad 3625818 3715106 3805770 3897813) (quad 3991238 4086048 4182245 4279831))) (n (n (quad 4378808 4479177 4580939 4684095) (quad 4788645 4894589 5001927 5110659)) (n (quad 5220785 5332305 5445219 5559527) (quad 5675229 5792325 5910815 6030699)))) (quadraticTree 5 6151977 122672 1394)) (quadraticTree 6 10768905 167280 1394))) (quadraticTree 8 24285129 256496 1394)) (quadraticTree 9 135448265 613360 1394))
theorem rank_eq_73_33 : buildWUTables 73 33 = (baseRank_73_33, tailRank_73_33) := by
  decide +kernel
private theorem baseStats_73_33 : tailBase 73 33 = (50881, 2595628, 2128468, 143534604) := by decide +kernel
private theorem plateStats_73_33 : tailPlate 73 33 = (1394, 67337) := by decide +kernel
theorem groupStats_176_73_33 : statsWU 176 73 33 = (195857, 20645140, 9131516, 2521358468) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_177_73_33 : statsWU 177 73 33 = (197251, 20891878, 9198853, 2565031094) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_178_73_33 : statsWU 178 73 33 = (198645, 21140010, 9266190, 2609198590) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_182_73_33 : statsWU 182 73 33 = (204221, 22146478, 9535538, 2790873034) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_183_73_33 : statsWU 183 73 33 = (205615, 22401580, 9602875, 2837556700) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_189_73_33 : statsWU 189 73 33 = (213979, 23961466, 10006897, 3128499834) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_190_73_33 : statsWU 190 73 33 = (215373, 24226326, 10074234, 3178823234) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_192_73_33 : statsWU 192 73 33 = (218161, 24760228, 10208908, 3281066164) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_193_73_33 : statsWU 193 73 33 = (219555, 25029270, 10276245, 3332991270) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_194_73_33 : statsWU 194 73 33 = (220949, 25299706, 10343582, 3385455854) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_195_73_33 : statsWU 195 73 33 = (222343, 25571536, 10410919, 3438462704) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_197_73_33 : statsWU 197 73 33 = (225131, 26119378, 10545593, 3546114354) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_198_73_33 : statsWU 198 73 33 = (226525, 26395390, 10612930, 3600764730) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_203_73_33 : statsWU 203 73 33 = (233495, 27796360, 10949615, 3882373640) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_204_73_33 : statsWU 204 73 33 = (234889, 28080736, 11016952, 3940386344) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_205_73_33 : statsWU 205 73 33 = (236283, 28366506, 11084289, 3998969194) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_234_73_33 : statsWU 234 73 33 = (276709, 37260226, 13037062, 5958417414) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_235_73_33 : statsWU 235 73 33 = (278103, 37587816, 13104399, 6035401064) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_236_73_33 : statsWU 236 73 33 = (279497, 37916800, 13171736, 6113041288) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_237_73_33 : statsWU 237 73 33 = (280891, 38247178, 13239073, 6191340874) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_238_73_33 : statsWU 238 73 33 = (282285, 38578950, 13306410, 6270302610) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_239_73_33 : statsWU 239 73 33 = (283679, 38912116, 13373747, 6349929284) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_240_73_33 : statsWU 240 73 33 = (285073, 39246676, 13441084, 6430223684) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_241_73_33 : statsWU 241 73 33 = (286467, 39582630, 13508421, 6511188598) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_242_73_33 : statsWU 242 73 33 = (287861, 39919978, 13575758, 6592826814) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_243_73_33 : statsWU 243 73 33 = (289255, 40258720, 13643095, 6675141120) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_244_73_33 : statsWU 244 73 33 = (290649, 40598856, 13710432, 6758134304) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_245_73_33 : statsWU 245 73 33 = (292043, 40940386, 13777769, 6841809154) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_246_73_33 : statsWU 246 73 33 = (293437, 41283310, 13845106, 6926168458) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_247_73_33 : statsWU 247 73 33 = (294831, 41627628, 13912443, 7011215004) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_248_73_33 : statsWU 248 73 33 = (296225, 41973340, 13979780, 7096951580) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_249_73_33 : statsWU 249 73 33 = (297619, 42320446, 14047117, 7183380974) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_250_73_33 : statsWU 250 73 33 = (299013, 42668946, 14114454, 7270505974) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_251_73_33 : statsWU 251 73 33 = (300407, 43018840, 14181791, 7358329368) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_252_73_33 : statsWU 252 73 33 = (301801, 43370128, 14249128, 7446853944) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_264_73_33 : statsWU 264 73 33 = (318529, 47694316, 15057172, 8564855884) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_265_73_33 : statsWU 265 73 33 = (319923, 48063726, 15124509, 8662749534) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_266_73_33 : statsWU 266 73 33 = (321317, 48434530, 15191846, 8761383398) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_267_73_33 : statsWU 267 73 33 = (322711, 48806728, 15259183, 8860760264) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_268_73_33 : statsWU 268 73 33 = (324105, 49180320, 15326520, 8960882920) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_269_73_33 : statsWU 269 73 33 = (325499, 49555306, 15393857, 9061754154) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_270_73_33 : statsWU 270 73 33 = (326893, 49931686, 15461194, 9163376754) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_271_73_33 : statsWU 271 73 33 = (328287, 50309460, 15528531, 9265753508) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)

def baseRank_74_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1442 2919 4432) (quad 7382 10400 13487 18003)) (n (quad 22617 27330 33461 39717) (quad 46099 53885 61820 69905))) (n (n (quad 79377 89019 98832 110012) (quad 121380 132937 145838 158942)) (n (quad 172250 186876 201717 216774) (quad 233120 249690 266485 284537)))) (n (n (n (quad 302819 321332 341067 361035) (quad 381237 402623 424243 446098)) (n (quad 469099 492333 515804 540381) (quad 565192 590240 616356 642705))) (n (n (quad 669293 696909 724759 752848) (quad 781927 811239 840792 871295)) (n (quad 902032 933010 964900 997023) (quad 1029389 1062627 1096099 1129814))))) (n (n (n (n (quad 1164363 1199145 1234172 1269993) (quad 1306048 1342348 1379404 1416693)) (n (quad 1454229 1492481 1530967 1569700) (quad 1609111 1648755 1688648 1729179))) (n (n (quad 1769944 1810958 1852572 1894419) (quad 1936517 1979175 2022067 2065210)) (n (quad 2108875 2152773 2196924 2241557) (quad 2286424 2331544 2377108 2422905)))) (n (n (n (quad 2468957 2515413 2562103 2609048) (quad 2656359 2703903 2751704 2799831)) (n (quad 2848192 2896810 2945716 2994855) (quad 3044253 3093899 3143779 3193918))) (n (n (quad 3244267 3294850 3345655 3396670) (quad 3447883 3499283 3550859 3602600)) (n (quad 3654496 3706537 3758713 3811015) (quad 3863434 3915961 3968588 4021307)))))) (n (n (n (n (n (quad 4074110 4126990 4179940 4232953) (quad 4286023 4339144 4392310 4445516)) (n (quad 4498757 4552028 4605325 4658644) (quad 4711981 4765333 4818697 4872070))) (n (n (quad 4925450 4978835 5032223 5085613) (quad 5139004 5192395 5245786 5299177)) (n (quad 5352568 5405959 5459350 5512741) (quad 5566132 5619523 5672914 5726305)))) (quadraticTree 5 5779696 53391 0)) (quadraticTree 6 7488208 53391 0))) (quadraticTree 8 10905232 53391 0)) (quadraticTree 9 24573328 53391 0))
def tailRank_74_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37218 41038)) (n (quad 45142 49544 54255 59289) (quad 64658 70375 76452 82903))) (n (n (quad 89739 96974 104620 112690) (quad 121196 130152 139569 149461)) (n (quad 159840 170719 182110 194027) (quad 206481 219486 233054 247198))))) (n (n (n (n (quad 261930 277264 293211 309785) (quad 326998 344863 363392 382599)) (n (quad 402495 423094 444408 466450) (quad 489232 512768 537069 562149))) (n (n (quad 588020 614695 642186 670507) (quad 699669 729686 760570 792334)) (n (quad 824990 858552 893031 928441) (quad 964794 1002103 1040380 1079639)))) (n (n (n (quad 1119891 1161150 1203428 1246738) (quad 1291092 1336504 1382985 1430549)) (n (quad 1479208 1528975 1579862 1631883) (quad 1685049 1739374 1794870 1851550))) (n (n (quad 1909426 1968511 2028817 2090356) (quad 2153140 2217180 2282487 2349072)) (n (quad 2416945 2486116 2556595 2628391) (quad 2701513 2775970 2851770 2928921)))))) (n (n (n (n (n (quad 3007431 3087307 3168556 3251185) (quad 3335200 3420607 3507412 3595620)) (n (quad 3685236 3776265 3868711 3962578) (quad 4057870 4154590 4252741 4352326))) (n (n (quad 4453347 4555806 4659705 4765045) (quad 4871827 4980052 5089720 5200831)) (n (quad 5313385 5427382 5542822 5659705) (quad 5778031 5897800 6019012 6141667)))) (quadraticTree 5 6265765 125541 1443)) (quadraticTree 6 10998805 171717 1443))) (quadraticTree 8 24897781 264069 1443)) (quadraticTree 9 139598965 633477 1443))
theorem rank_eq_74_36 : buildWUTables 74 36 = (baseRank_74_36, tailRank_74_36) := by
  decide +kernel
private theorem baseStats_74_36 : tailBase 74 36 = (53391, 2762864, 2277091, 154918556) := by decide +kernel
private theorem plateStats_74_36 : tailPlate 74 36 = (1443, 70929) := by decide +kernel
theorem groupStats_185_74_36 : statsWU 185 74 36 = (215007, 23692136, 10221139, 3034188404) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_186_74_36 : statsWU 186 74 36 = (216450, 23960534, 10292068, 3084110432) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_187_74_36 : statsWU 187 74 36 = (217893, 24230375, 10362997, 3134570699) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_188_74_36 : statsWU 188 74 36 = (219336, 24501659, 10433926, 3185572091) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_189_74_36 : statsWU 189 74 36 = (220779, 24774386, 10504855, 3237117494) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_190_74_36 : statsWU 190 74 36 = (222222, 25048556, 10575784, 3289209794) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_191_74_36 : statsWU 191 74 36 = (223665, 25324169, 10646713, 3341851877) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_192_74_36 : statsWU 192 74 36 = (225108, 25601225, 10717642, 3395046629) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_193_74_36 : statsWU 193 74 36 = (226551, 25879724, 10788571, 3448796936) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_194_74_36 : statsWU 194 74 36 = (227994, 26159666, 10859500, 3503105684) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_195_74_36 : statsWU 195 74 36 = (229437, 26441051, 10930429, 3557975759) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_196_74_36 : statsWU 196 74 36 = (230880, 26723879, 11001358, 3613410047) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_197_74_36 : statsWU 197 74 36 = (232323, 27008150, 11072287, 3669411434) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_198_74_36 : statsWU 198 74 36 = (233766, 27293864, 11143216, 3725982806) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_199_74_36 : statsWU 199 74 36 = (235209, 27581021, 11214145, 3783127049) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_200_74_36 : statsWU 200 74 36 = (236652, 27869621, 11285074, 3840847049) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_201_74_36 : statsWU 201 74 36 = (238095, 28159664, 11356003, 3899145692) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_202_74_36 : statsWU 202 74 36 = (239538, 28451150, 11426932, 3958025864) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_203_74_36 : statsWU 203 74 36 = (240981, 28744079, 11497861, 4017490451) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_231_74_36 : statsWU 231 74 36 = (281385, 37531949, 13483873, 5931488537) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_232_74_36 : statsWU 232 74 36 = (282828, 37866725, 13554802, 6009156569) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_239_74_36 : statsWU 239 74 36 = (292929, 40250561, 14051305, 6571782269) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_240_74_36 : statsWU 240 74 36 = (294372, 40596881, 14122234, 6654899069) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_241_74_36 : statsWU 241 74 36 = (295815, 40944644, 14193163, 6738709952) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_242_74_36 : statsWU 242 74 36 = (297258, 41293850, 14264092, 6823217804) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_244_74_36 : statsWU 244 74 36 = (300144, 41996591, 14405950, 6994335959) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_245_74_36 : statsWU 245 74 36 = (301587, 42350126, 14476879, 7080952034) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_246_74_36 : statsWU 246 74 36 = (303030, 42705104, 14547808, 7168276622) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_247_74_36 : statsWU 247 74 36 = (304473, 43061525, 14618737, 7256312609) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_248_74_36 : statsWU 248 74 36 = (305916, 43419389, 14689666, 7345062881) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_250_74_36 : statsWU 250 74 36 = (308802, 44139446, 14831524, 7524717824) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_259_74_36 : statsWU 259 74 36 = (321789, 47451131, 15469885, 8369284079) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_267_74_36 : statsWU 267 74 36 = (333333, 50492975, 16037317, 9170870579) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_268_74_36 : statsWU 268 74 36 = (334776, 50879699, 16108246, 9274512611) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_269_74_36 : statsWU 269 74 36 = (336219, 51267866, 16179175, 9378929534) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)

def baseRank_75_39 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1481 2998 4551) (quad 7581 10680 13848 18486)) (n (quad 23223 28059 34355 40777) (quad 47325 55320 63465 71760))) (n (n (quad 81486 91383 101451 112931) (quad 124600 136458 149706 163158)) (n (quad 176814 191835 207072 222525) (quad 239315 256330 273570 292116)))) (n (n (n (quad 310893 329901 350181 370695) (quad 391443 413426 435643 458095)) (n (quad 481743 505625 529742 555017) (quad 580525 606269 633132 660228))) (n (n (quad 687560 715973 744618 773500) (quad 803424 833580 863973 895370)) (n (quad 926998 958864 991695 1024757) (quad 1058057 1092284 1126741 1161437))))) (n (n (n (n (quad 1197021 1232835 1268888 1305791) (quad 1342923 1380295 1418478 1456890)) (n (quad 1495542 1534967 1574620 1614514) (quad 1655142 1695998 1737095 1778888))) (n (n (quad 1820908 1863170 1906089 1949235) (quad 1992623 2036630 2080863 2125339)) (n (quad 2170395 2215677 2261202 2307269) (quad 2353561 2400097 2447136 2494400)))) (n (n (n (quad 2541908 2589881 2638078 2686520) (quad 2735388 2784480 2833817 2883542)) (n (quad 2933490 2983684 3034227 3084993) (quad 3136005 3187328 3238873 3290665))) (n (n (quad 3342729 3395015 3447548 3500315) (quad 3553304 3606503 3659900 3713484)) (n (quad 3767244 3821169 3875249 3929474) (quad 3983834 4038320 4092923 4147634)))))) (n (n (n (n (n (quad 4202445 4257348 4312335 4367399) (quad 4422533 4477730 4532984 4588289)) (n (quad 4643639 4699029 4754454 4809909) (quad 4865390 4920893 4976414 5031950))) (n (n (quad 5087498 5143055 5198619 5254188) (quad 5309760 5365334 5420909 5476484)) (n (quad 5532059 5587634 5643209 5698784) (quad 5754359 5809934 5865509 5921084)))) (quadraticTree 5 5976659 55575 0)) (quadraticTree 6 7755059 55575 0))) (quadraticTree 8 11311859 55575 0)) (quadraticTree 9 25539059 55575 0))
def tailRank_75_39 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41040)) (n (quad 45147 49552 54268 59308) (quad 64685 70411 76500 82964))) (n (n (quad 89816 97069 104736 112829) (quad 121362 130347 139797 149725)) (n (quad 160144 171066 182505 194473) (quad 206983 220048 233681 247894))))) (n (n (n (n (quad 262701 278114 294146 310810) (quad 328119 346085 364722 384042)) (n (quad 404058 424783 446230 468411) (quad 491340 515029 539491 564739))) (n (n (quad 590786 617644 645327 673847) (quad 703217 733450 764559 796556)) (n (quad 829455 863268 898008 933688) (quad 970321 1007919 1046496 1086064)))) (n (n (n (quad 1126636 1168225 1210844 1254505) (quad 1299222 1345007 1391873 1439833)) (n (quad 1488900 1539086 1590405 1642869) (quad 1696491 1751284 1807261 1864434))) (n (n (quad 1922817 1982422 2043262 2105350) (quad 2168698 2233318 2299222 2366421)) (n (quad 2434926 2504748 2575897 2648383) (quad 2722216 2797405 2873959 2951887)))))) (n (n (n (n (n (quad 3031197 3111897 3193995 3277498) (quad 3362413 3448747 3536506 3625696)) (n (quad 3716323 3808392 3901908 3996876) (quad 4093300 4191184 4290532 4391347))) (n (n (quad 4493632 4597390 4702623 4809333) (quad 4917522 5027191 5138341 5250973)) (n (quad 5365087 5480683 5597761 5716321) (quad 5836363 5957887 6080893 6205381)))) (quadraticTree 5 6331351 127452 1482)) (quadraticTree 6 11144887 174876 1482))) (quadraticTree 8 25324663 269724 1482)) (quadraticTree 9 142746487 649116 1482))
theorem rank_eq_75_39 : buildWUTables 75 39 = (baseRank_75_39, tailRank_75_39) := by
  decide +kernel
private theorem baseStats_75_39 : tailBase 75 39 = (55575, 2915341, 2403557, 165699209) := by decide +kernel
private theorem plateStats_75_39 : tailPlate 75 39 = (1482, 73853) := by decide +kernel
theorem groupStats_257_75_39 : statsWU 257 75 39 = (326781, 47935537, 15918656, 8395897289) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_258_75_39 : statsWU 258 75 39 = (328263, 48317893, 15992509, 8494545137) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_259_75_39 : statsWU 259 75 39 = (329745, 48701731, 16066362, 8593959179) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_260_75_39 : statsWU 260 75 39 = (331227, 49087051, 16140215, 8694142379) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_261_75_39 : statsWU 261 75 39 = (332709, 49473853, 16214068, 8795097701) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_262_75_39 : statsWU 262 75 39 = (334191, 49862137, 16287921, 8896828109) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_263_75_39 : statsWU 263 75 39 = (335673, 50251903, 16361774, 8999336567) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_264_75_39 : statsWU 264 75 39 = (337155, 50643151, 16435627, 9102626039) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_265_75_39 : statsWU 265 75 39 = (338637, 51035881, 16509480, 9206699489) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_266_75_39 : statsWU 266 75 39 = (340119, 51430093, 16583333, 9311559881) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_267_75_39 : statsWU 267 75 39 = (341601, 51825787, 16657186, 9417210179) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_268_75_39 : statsWU 268 75 39 = (343083, 52222963, 16731039, 9523653347) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_269_75_39 : statsWU 269 75 39 = (344565, 52621621, 16804892, 9630892349) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_270_75_39 : statsWU 270 75 39 = (346047, 53021761, 16878745, 9738930149) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_271_75_39 : statsWU 271 75 39 = (347529, 53423383, 16952598, 9847769711) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_272_75_39 : statsWU 272 75 39 = (349011, 53826487, 17026451, 9957413999) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_273_75_39 : statsWU 273 75 39 = (350493, 54231073, 17100304, 10067865977) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)

def baseRank_76_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1520 3077 4670) (quad 7779 10959 14208 18966)) (n (quad 23826 28785 35243 41831) (quad 48545 56745 65100 73605))) (n (n (quad 83580 93732 104055 115829) (quad 127799 139958 153546 167346)) (n (quad 181350 196758 212391 228240) (quad 245465 262925 280610 299640)))) (n (n (n (quad 318912 338415 359229 380289) (quad 401583 424151 446966 470015)) (n (quad 494299 518830 543595 569556) (quad 595764 622206 649805 677651))) (n (n (quad 705731 734929 764374 794053) (quad 824811 855816 887055 919334)) (n (quad 951860 984620 1018381 1052389) (quad 1086631 1121835 1157286 1192971))))) (n (n (n (n (quad 1229579 1266434 1303523 1341496) (quad 1379716 1418170 1457469 1497015)) (n (quad 1536795 1577381 1618214 1659281) (quad 1701115 1743196 1785511 1828554))) (n (n (quad 1871844 1915368 1959581 2004041) (quad 2048735 2094079 2139670 2185495)) (n (quad 2231931 2278614 2325531 2373020) (quad 2420756 2468726 2517229 2565979)))) (n (n (n (quad 2614963 2664441 2714166 2764125) (quad 2814539 2865200 2916095 2967406)) (n (quad 3018964 3070756 3122925 3175341) (quad 3227991 3280979 3334214 3387683))) (n (n (quad 3441451 3495466 3549715 3604224) (quad 3658980 3713970 3769182 3824604)) (n (quad 3880224 3936031 3992014 4048162) (quad 4104465 4160913 4217496 4274205)))))) (n (n (n (n (n (quad 4331031 4387965 4444999 4502125) (quad 4559335 4616622 4673979 4731399)) (n (quad 4788876 4846404 4903977 4961590) (quad 5019238 5076916 5134620 5192346))) (n (n (quad 5250090 5307849 5365620 5423400) (quad 5481187 5538979 5596774 5654571)) (n (quad 5712369 5770167 5827965 5885763) (quad 5943561 6001359 6059157 6116955)))) (quadraticTree 5 6174753 57798 0)) (quadraticTree 6 8024289 57798 0))) (quadraticTree 8 11723361 57798 0)) (quadraticTree 9 26519649 57798 0))
def tailRank_76_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45149 49556 54275 59319) (quad 64701 70434 76531 83005))) (n (n (quad 89869 97136 104819 112931) (quad 121485 130494 139971 149929)) (n (quad 160381 171340 182819 194831) (quad 207389 220506 234195 248469))))) (n (n (n (n (quad 263341 278824 294931 311675) (quad 329069 347126 365859 385281)) (n (quad 405405 426244 447811 470119) (quad 493181 517010 541619 567021))) (n (n (quad 593229 620256 648115 676819) (quad 706381 736814 768131 800345)) (n (quad 833469 867516 902499 938431) (quad 975325 1013194 1052051 1091909)))) (n (n (n (quad 1132781 1174680 1217619 1261611) (quad 1306669 1352806 1400035 1448369)) (n (quad 1497821 1548404 1600131 1653015) (quad 1707069 1762306 1818739 1876381))) (n (n (quad 1935245 1995344 2056691 2119299) (quad 2183181 2248350 2314818 2382597)) (n (quad 2451699 2522135 2593916 2667053) (quad 2741556 2817435 2894700 2973360)))))) (n (n (n (n (n (quad 3053424 3134901 3217799 3302126) (quad 3387890 3475098 3563757 3653874)) (n (quad 3745455 3838506 3933033 4029041) (quad 4126535 4225520 4326000 4427979))) (n (n (quad 4531461 4636449 4742946 4850955) (quad 4960478 5071517 5184074 5298150)) (n (quad 5413746 5530863 5649501 5769660) (quad 5891340 6014541 6139263 6265506)))) (quadraticTree 5 6393270 129285 1521)) (quadraticTree 6 11284806 177957 1521))) (quadraticTree 8 25740390 275301 1521)) (quadraticTree 9 145862886 664677 1521))
theorem rank_eq_76_42 : buildWUTables 76 42 = (baseRank_76_42, tailRank_76_42) := by
  decide +kernel
private theorem baseStats_76_42 : tailBase 76 42 = (57798, 3072927, 2533726, 177006375) := by decide +kernel
private theorem plateStats_76_42 : tailPlate 76 42 = (1521, 76817) := by decide +kernel
theorem groupStats_251_76_42 : statsWU 251 76 42 = (325494, 46841223, 16053518, 8024113071) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_252_76_42 : statsWU 252 76 42 = (327015, 47224515, 16130335, 8120702655) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_253_76_42 : statsWU 253 76 42 = (328536, 47609328, 16207152, 8218060344) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_254_76_42 : statsWU 254 76 42 = (330057, 47995662, 16283969, 8316189180) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_255_76_42 : statsWU 255 76 42 = (331578, 48383517, 16360786, 8415092205) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_256_76_42 : statsWU 256 76 42 = (333099, 48772893, 16437603, 8514772461) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_257_76_42 : statsWU 257 76 42 = (334620, 49163790, 16514420, 8615232990) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_258_76_42 : statsWU 258 76 42 = (336141, 49556208, 16591237, 8716476834) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_259_76_42 : statsWU 259 76 42 = (337662, 49950147, 16668054, 8818507035) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_260_76_42 : statsWU 260 76 42 = (339183, 50345607, 16744871, 8921326635) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_261_76_42 : statsWU 261 76 42 = (340704, 50742588, 16821688, 9024938676) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_266_76_42 : statsWU 266 76 42 = (348309, 52750308, 17205773, 9554991966) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_267_76_42 : statsWU 267 76 42 = (349830, 53156415, 17282590, 9663422535) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_268_76_42 : statsWU 268 76 42 = (351351, 53564043, 17359407, 9772666839) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_269_76_42 : statsWU 269 76 42 = (352872, 53973192, 17436224, 9882727920) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_270_76_42 : statsWU 270 76 42 = (354393, 54383862, 17513041, 9993608820) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_271_76_42 : statsWU 271 76 42 = (355914, 54796053, 17589858, 10105312581) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_272_76_42 : statsWU 272 76 42 = (357435, 55209765, 17666675, 10217842245) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_273_76_42 : statsWU 273 76 42 = (358956, 55624998, 17743492, 10331200854) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)

def baseRank_93_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2249 4541 6880) (quad 11460 16127 20882 27870)) (n (quad 34984 42226 51689 61315) (quad 71106 83103 95297 107690))) (n (n (quad 122271 137080 152119 169325) (quad 186787 204507 224370 244514)) (n (quad 264941 287484 310330 333481) (quad 358718 384277 410160 438096)))) (n (n (n (quad 466370 494984 525615 556597) (quad 587932 621245 654919 688956)) (n (quad 724929 761270 797981 836583) (quad 875557 914905 956097 997663))) (n (n (quad 1039607 1083346 1127462 1171957) (quad 1218200 1264819 1311821 1360519)) (n (quad 1409596 1459055 1510163 1561648) (quad 1613519 1666987 1720835 1775068))))) (n (n (n (n (quad 1830851 1887012 1943562 2001610) (quad 2060039 2118856 2179124 2239771)) (n (quad 2300810 2363248 2426068 2489279) (quad 2553842 2618785 2684123 2750761))) (n (n (quad 2817782 2885197 2953865 3022914) (quad 3092361 3163009 3234041 3305470)) (n (quad 3378053 3451018 3524384 3598852) (quad 3673705 3748958 3825266 3901957)))) (n (n (n (quad 3979052 4057150 4135634 4214521) (quad 4294364 4374591 4455225 4536763)) (n (quad 4618688 4701019 4784207 4867780) (quad 4951763 5036551 5121727 5207312))) (n (n (quad 5293655 5380384 5467526 5555374) (quad 5643611 5732260 5821568 5911263)) (n (quad 6001374 6092092 6183200 6274723) (quad 6366806 6459277 6552167 6645565)))))) (n (n (n (n (n (quad 6739354 6833561 6928229 7023286) (quad 7118765 7214653 7310933 7407634)) (n (quad 7504697 7602151 7699980 7798170) (quad 7896705 7995615 8094840 8194410))) (n (n (quad 8294310 8394525 8495041 8595844) (quad 8696920 8798256 8899839 9001656)) (n (quad 9103695 9205944 9308391 9411025) (quad 9513835 9616810 9719940 9823215)))) (n (n (n (quad 9926625 10030161 10133814 10237575) (quad 10341436 10445389 10549426 10653540)) (n (quad 10757724 10861971 10966275 11070630) (quad 11175030 11279470 11383945 11488450))) (n (n (quad 11592981 11697534 11802105 11906691) (quad 12011289 12115896 12220510 12325129)) (n (quad 12429751 12534375 12639000 12743625) (quad 12848250 12952875 13057500 13162125))))) (quadraticTree 6 13266750 104625 0))) (quadraticTree 8 19962750 104625 0)) (quadraticTree 9 46746750 104625 0))
def tailRank_93_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76635 83161))) (n (n (quad 90092 97445 105234 113476) (quad 122185 131379 141071 151280)) (n (quad 162019 173306 185155 197584) (quad 210606 224240 238499 253401))))) (n (n (n (n (quad 268960 285194 302116 319745) (quad 338094 357181 377020 397629)) (n (quad 419021 441215 464224 488066) (quad 512755 538309 564741 592070))) (n (n (quad 620309 649476 679585 710654) (quad 742696 775730 809769 844831)) (n (quad 880930 918084 956306 995615) (quad 1036024 1077551 1120210 1164019)))) (n (n (n (quad 1208991 1255145 1302494 1351056) (quad 1400845 1451879 1504171 1557740)) (n (quad 1612599 1668766 1726255 1785084) (quad 1845266 1906820 1969759 2034101))) (n (n (quad 2099860 2167054 2235696 2305805) (quad 2377394 2450481 2525080 2601209)) (n (quad 2678881 2758115 2838924 2921326) (quad 3005335 3090969 3178241 3267170)))))) (n (n (n (n (n (quad 3357769 3450056 3544045 3639754) (quad 3737196 3836390 3937349 4040091)) (n (quad 4144630 4250983 4359164 4469190) (quad 4581075 4694835 4810485 4928040))) (n (n (quad 5047515 5168925 5292284 5417606) (quad 5544905 5674194 5805486 5938794)) (n (quad 6074130 6211506 6350934 6492425) (quad 6635990 6781640 6929385 7079235)))) (n (n (n (quad 7231200 7385289 7541511 7699875) (quad 7860389 8023061 8187899 8354910)) (n (quad 8524101 8695479 8869050 9044820) (quad 9222795 9402980 9585380 9770000))) (n (n (quad 9956844 10145916 10337220 10530759) (quad 10726536 10924554 11124815 11327321)) (n (quad 11532074 11739075 11948325 12159825) (quad 12373575 12589575 12807825 13028325))))) (quadraticTree 6 13251075 225000 2250))) (quadraticTree 8 32187075 369000 2250)) (quadraticTree 9 200091075 945000 2250))
theorem rank_eq_93_44 : buildWUTables 93 44 = (baseRank_93_44, tailRank_93_44) := by
  decide +kernel
private theorem baseStats_93_44 : tailBase 93 44 = (104625, 6821250, 5612880, 481568250) := by decide +kernel
private theorem plateStats_93_44 : tailPlate 93 44 = (2250, 138945) := by decide +kernel
theorem groupStats_265_93_44 : statsWU 265 93 44 = (493875, 76497000, 29650365, 13924317000) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_266_93_44 : statsWU 266 93 44 = (496125, 77095500, 29789310, 14083518000) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_267_93_44 : statsWU 267 93 44 = (498375, 77696250, 29928255, 14243918250) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_268_93_44 : statsWU 268 93 44 = (500625, 78299250, 30067200, 14405522250) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_269_93_44 : statsWU 269 93 44 = (502875, 78904500, 30206145, 14568334500) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_272_93_44 : statsWU 272 93 44 = (509625, 80733750, 30622980, 15064065750) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_273_93_44 : statsWU 273 93 44 = (511875, 81348000, 30761925, 15231756000) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_274_93_44 : statsWU 274 93 44 = (514125, 81964500, 30900870, 15400677000) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_275_93_44 : statsWU 275 93 44 = (516375, 82583250, 31039815, 15570833250) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_276_93_44 : statsWU 276 93 44 = (518625, 83204250, 31178760, 15742229250) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_277_93_44 : statsWU 277 93 44 = (520875, 83827500, 31317705, 15914869500) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_279_93_44 : statsWU 279 93 44 = (525375, 85080750, 31595595, 16263900750) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_280_93_44 : statsWU 280 93 44 = (527625, 85710750, 31734540, 16440300750) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_281_93_44 : statsWU 281 93 44 = (529875, 86343000, 31873485, 16617963000) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_282_93_44 : statsWU 282 93 44 = (532125, 86977500, 32012430, 16796892000) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_283_93_44 : statsWU 283 93 44 = (534375, 87614250, 32151375, 16977092250) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_284_93_44 : statsWU 284 93 44 = (536625, 88253250, 32290320, 17158568250) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_285_93_44 : statsWU 285 93 44 = (538875, 88894500, 32429265, 17341324500) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_286_93_44 : statsWU 286 93 44 = (541125, 89538000, 32568210, 17525365500) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_287_93_44 : statsWU 287 93 44 = (543375, 90183750, 32707155, 17710695750) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_288_93_44 : statsWU 288 93 44 = (545625, 90831750, 32846100, 17897319750) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_297_93_44 : statsWU 297 93 44 = (565875, 96765000, 34096605, 19635897000) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_298_93_44 : statsWU 298 93 44 = (568125, 97435500, 34235550, 19835706000) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_325_93_44 : statsWU 325 93 44 = (628875, 116389500, 37987065, 25753039500) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_326_93_44 : statsWU 326 93 44 = (631125, 117123000, 38126010, 25992160500) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_327_93_44 : statsWU 327 93 44 = (633375, 117858750, 38264955, 26232750750) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)

def baseRank_112_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3232 6515 9856) (quad 16418 23086 29861 39849)) (n (quad 49990 60289 73786 87484) (quad 101385 118469 135797 153372))) (n (n (quad 174111 195135 216447 240901) (quad 265678 290781 319001 347579)) (n (quad 376518 408546 440964 473775) (quad 509644 545932 582642 622376)))) (n (n (n (quad 662555 703182 746796 790878) (quad 835431 882931 930919 979398)) (n (quad 1030781 1082669 1135065 1190319) (quad 1246092 1302387 1361491 1421125))) (n (n (quad 1481292 1544216 1607678 1671681) (quad 1738386 1805634 1873429 1943869)) (n (quad 2014857 2086396 2160524 2235202) (quad 2310437 2388201 2466520 2545397))))) (n (n (n (n (quad 2626747 2708651 2791119 2875997) (quad 2961434 3047433 3135786 3224695)) (n (quad 3314172 3405939 3498267 3591161) (quad 3686289 3781975 3878233 3976661))) (n (n (quad 4075652 4175213 4276888 4379123) (quad 4481934 4586795 4692221 4798221)) (n (quad 4906215 5014771 5123907 5234973) (quad 5346606 5458817 5572902 5687551)))) (n (n (n (quad 5802784 5919827 6037439 6155633) (quad 6275581 6396095 6517197 6639989)) (n (quad 6763352 6887301 7012884 7139035) (quad 7265778 7394091 7522977 7652453))) (n (n (quad 7783443 7915003 8047159 8180765) (quad 8314946 8449721 8585890 8722631)) (n (quad 8859972 8998643 9137891 9277737) (quad 9418857 9560551 9702849 9846357)))))) (n (n (n (n (n (quad 9990444 10135133 10280976 10427395) (quad 10574422 10722539 10871237 11020541)) (n (quad 11170879 11321795 11473323 11625821) (quad 11778902 11932593 12087198 12242383))) (n (n (quad 12398184 12554835 12712071 12869921) (quad 13028565 13187791 13347637 13508213)) (n (quad 13669376 13831157 13993612 14156651) (quad 14320314 14484587 14649449 14814933)))) (n (n (n (quad 14980971 15147596 15314788 15482532) (quad 15650808 15819650 15988989 16158859)) (n (quad 16329241 16500119 16671474 16843341) (quad 17015650 17188436 17361681 17535368))) (n (n (quad 17709480 17884000 18058912 18234200) (quad 18409848 18585841 18762164 18938802)) (n (quad 19115741 19292967 19470466 19648225) (quad 19826231 20004471 20182933 20361605))))) (n (n (n (n (quad 20540475 20719532 20898765 21078163) (quad 21257716 21437414 21617247 21797206)) (n (quad 21977282 22157466 22337750 22518126) (quad 22698586 22879123 23059730 23240400))) (n (n (quad 23421127 23601905 23782728 23963591) (quad 24144489 24325417 24506371 24687347)) (n (quad 24868341 25049350 25230371 25411401) (quad 25592438 25773480 25954525 26135572)))) (quadraticTree 5 26316620 181048 0)))) (quadraticTree 8 32110156 181048 0)) (quadraticTree 9 78458444 181048 0))
def tailRank_112_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141245 151522)) (n (quad 162347 173739 185715 198295) (quad 211495 225336 239834 255010))))) (n (n (n (n (quad 270880 287466 304783 322854) (quad 341694 361326 381765 403034)) (n (quad 425148 448130 471995 496766) (quad 522458 549094 576689 605266))) (n (n (quad 634840 665434 697063 729750) (quad 763510 798366 834333 871434)) (n (quad 909684 949106 989715 1031534) (quad 1074578 1118870 1164425 1211266)))) (n (n (n (quad 1259408 1308874 1359679 1411846) (quad 1465390 1520334 1576693 1634490)) (n (quad 1693740 1754466 1816683 1880414) (quad 1945674 2012486 2080865 2150834))) (n (n (quad 2222408 2295610 2370455 2446966) (quad 2525158 2605054 2686669 2770026)) (n (quad 2855140 2942034 3030723 3121230) (quad 3213570 3307766 3403833 3501794)))))) (n (n (n (n (n (quad 3601664 3703466 3807215 3912934) (quad 4020638 4130350 4242085 4355866)) (n (quad 4471708 4589634 4709659 4831806) (quad 4956090 5082534 5211153 5341970))) (n (n (quad 5475000 5610266 5747783 5887574) (quad 6029654 6174046 6320765 6469834)) (n (quad 6621268 6775090 6931315 7089966) (quad 7251058 7414614 7580649 7749186)))) (n (n (n (quad 7920240 8093833 8269981 8448705) (quad 8630021 8813950 9000508 9189715)) (n (quad 9381588 9576146 9773406 9973387) (quad 10176106 10381581 10589830 10800870))) (n (n (quad 11014718 11231391 11450905 11673276) (quad 11898520 12126652 12357687 12591640)) (n (quad 12828525 13068356 13311147 13556911) (quad 13805661 14057410 14312170 14569953))))) (n (n (n (n (quad 14830771 15094635 15361556 15631545) (quad 15904612 16180767 16460020 16742380)) (n (quad 17027856 17316457 17608191 17903066) (quad 18201090 18502270 18806613 19114126))) (n (n (quad 19424815 19738686 20055745 20375997) (quad 20699447 21026100 21355960 21689031)) (n (quad 22025317 22364821 22707546 23053495) (quad 23402670 23755073 24110706 24469570)))) (quadraticTree 5 24831666 365329 3233)))) (quadraticTree 8 38125762 468785 3233)) (quadraticTree 9 263659842 1296433 3233))
theorem rank_eq_112_52 : buildWUTables 112 52 = (baseRank_112_52, tailRank_112_52) := by
  decide +kernel
private theorem baseStats_112_52 : tailBase 112 52 = (181048, 14238132, 11698160, 1211999972) := by decide +kernel
private theorem plateStats_112_52 : tailPlate 112 52 = (3233, 240302) := by decide +kernel
theorem groupStats_302_112_52 : statsWU 302 112 52 = (798551, 142061253, 57595842, 29548595139) :=
  statsWU_of_cached (by decide) baseStats_112_52 plateStats_112_52 (by decide +kernel)
theorem groupStats_304_112_52 : statsWU 304 112 52 = (805017, 144023684, 58076446, 30144194564) :=
  statsWU_of_cached (by decide) baseStats_112_52 plateStats_112_52 (by decide +kernel)
theorem groupStats_364_112_52 : statsWU 364 112 52 = (998997, 208909994, 72494566, 51906843094) :=
  statsWU_of_cached (by decide) baseStats_112_52 plateStats_112_52 (by decide +kernel)

def baseRank_113_55 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3303 6660 10073) (quad 16783 23600 30525 40739)) (n (quad 51110 61638 75444 89454) (quad 103667 121144 138869 156840))) (n (n (quad 178058 199565 221358 246378) (quad 271725 297395 326269 355505)) (n (quad 385098 417869 451034 484587) (quad 521289 558414 595955 636613)))) (n (n (n (quad 677720 719268 763898 809000) (quad 854565 903174 952275 1001858)) (n (quad 1054444 1107539 1161132 1217684) (quad 1274759 1332345 1392843 1453875))) (n (n (quad 1515428 1579843 1644800 1710285) (quad 1778579 1847420 1916793 1988919)) (n (quad 2061594 2134803 2210707 2287162) (quad 2364151 2443778 2523955 2604668))))) (n (n (n (n (quad 2687959 2771802 2856180 2943079) (quad 3030529 3118516 3208964 3299965)) (n (quad 3391502 3485443 3579936 3674967) (quad 3772342 3870271 3968737 4069490))) (n (n (quad 4170796 4272641 4376713 4481340) (quad 4586505 4693840 4801729 4910158)) (n (quad 5020697 5131792 5243426 5357113) (quad 5471355 5586138 5702914 5820247)))) (n (n (n (quad 5938120 6057929 6178294 6299201) (quad 6421984 6545325 6669207 6794908)) (n (quad 6921166 7047967 7176527 7305646) (quad 7435307 7566670 7698591 7831056))) (n (n (quad 7965163 8099830 8235040 8371835) (quad 8509189 8647088 8786512 8926497)) (n (quad 9067026 9209023 9351580 9494683) (quad 9639194 9784267 9929885 10076854)))))) (n (n (n (n (n (quad 10224384 10372461 10521829 10671760) (quad 10822237 10973948 11126221 11279042)) (n (quad 11433037 11587596 11742702 11898925) (quad 12055711 12213046 12371438 12530395))) (n (n (quad 12689900 12850405 13011474 13173093) (quad 13335652 13498777 13662451 13827008)) (n (quad 13992130 14157803 14324299 14491362) (quad 14658975 14827354 14996299 15165796)))) (n (n (n (quad 15335999 15506770 15678092 15850063) (quad 16022601 16195692 16369372 16543621)) (n (quad 16718422 16893755 17069657 17246054) (quad 17422983 17600425 17778362 17956776))) (n (n (quad 18135649 18314964 18494704 18674852) (quad 18855392 19036308 19217584 19399205)) (n (quad 19581156 19763422 19945989 20128843) (quad 20311970 20495357 20678991 20862859))))) (n (n (n (n (quad 21046949 21231249 21415747 21600432) (quad 21785293 21970319 22155500 22340826)) (n (quad 22526287 22711874 22897578 23083390) (quad 23269302 23455306 23641394 23827559))) (n (n (quad 24013794 24200092 24386447 24572853) (quad 24759304 24945795 25132321 25318877)) (n (quad 25505459 25692063 25878685 26065322) (quad 26251971 26438629 26625294 26811964)))) (n (n (n (quad 26998637 27185312 27371988 27558664) (quad 27745340 27932016 28118692 28305368)) (n (quad 28492044 28678720 28865396 29052072) (quad 29238748 29425424 29612100 29798776))) (quadraticTree 4 29985452 186676 0))))) (quadraticTree 8 32972268 186676 0)) (quadraticTree 9 80761324 186676 0))
def tailRank_113_55 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173754 185742 198337) (quad 211559 225426 239959 255175))))) (n (n (n (n (quad 271095 287737 305121 323265) (quad 342190 361913 382455 403834)) (n (quad 426070 449181 473188 498108) (quad 523962 550768 578546 607314))) (n (n (quad 637093 667900 699756 732679) (quad 766689 801804 838045 875429)) (n (quad 913977 953707 994639 1036791) (quad 1080184 1124835 1170765 1217992)))) (n (n (n (quad 1266536 1316415 1367650 1420258) (quad 1474260 1529674 1586520 1644816)) (n (quad 1704583 1765838 1828602 1892893) (quad 1958731 2026134 2095123 2165715))) (n (n (quad 2237931 2311789 2387309 2464509) (quad 2543410 2624029 2706387 2790502)) (n (quad 2876394 2964081 3053584 3144920) (quad 3238110 3333172 3430126 3528990)))))) (n (n (n (n (n (quad 3629785 3732528 3837240 3943939) (quad 4052645 4163376 4276153 4390993)) (n (quad 4507917 4626943 4748091 4871379) (quad 4996828 5124455 5254281 5386324))) (n (n (quad 5520604 5657139 5795950 5937054) (quad 6080472 6226222 6374324 6524796)) (n (quad 6677659 6832930 6990630 7150777) (quad 7313391 7478490 7646095 7816223)))) (n (n (n (quad 7988895 8164129 8341945 8522361) (quad 8705398 8891073 9079407 9270418)) (n (quad 9464126 9660549 9859707 10061618) (quad 10266301 10473775 10684058 10897168))) (n (n (quad 11113123 11331940 11553636 11778228) (quad 12005732 12236164 12469540 12705875)) (n (quad 12945184 13187482 13432783 13681101) (quad 13932450 14186843 14444293 14704813))))) (n (n (n (n (quad 14968415 15235111 15504913 15777832) (quad 16053879 16333065 16615400 16900894)) (n (quad 17189557 17481398 17776426 18074650) (quad 18376078 18680718 18988578 19299665))) (n (n (quad 19613986 19931548 20252357 20576419) (quad 20903740 21234325 21568179 21905307)) (n (quad 22245713 22589401 22936375 23286638) (quad 23640193 23997043 24357190 24720636)))) (n (n (n (quad 25087383 25457432 25830784 26207440) (quad 26587400 26970664 27357232 27747104)) (n (quad 28140280 28536760 28936544 29339632) (quad 29746024 30155720 30568720 30985024))) (quadraticTree 4 31404632 422912 3304))))) (quadraticTree 8 38567704 475776 3304)) (quadraticTree 9 268208920 1321600 3304))
theorem rank_eq_113_55 : buildWUTables 113 55 = (baseRank_113_55, tailRank_113_55) := by
  decide +kernel
private theorem baseStats_113_55 : tailBase 113 55 = (186676, 14816788, 12206264, 1272687584) := by decide +kernel
private theorem plateStats_113_55 : tailPlate 113 55 = (3304, 248276) := by decide +kernel
theorem groupStats_264_113_55 : statsWU 264 113 55 = (688884, 109482996, 49944216, 20084143744) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)
theorem groupStats_365_113_55 : statsWU 365 113 55 = (1022588, 214599756, 75020092, 53479571544) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)

end Koala7000.Anchor25QCert
