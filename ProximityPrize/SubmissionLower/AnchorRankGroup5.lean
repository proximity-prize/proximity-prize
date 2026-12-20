import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_53_24 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 749 1521 2320) (quad 3860 5447 7082 9450)) (n (quad 11884 14386 17609 20915) (quad 24306 28403 32597 36890))) (n (n (quad 41871 46960 52159 58025) (quad 64007 70107 76850 83714)) (n (quad 90701 98304 106031 113884) (quad 122326 130893 139590 148846)))) (n (n (n (quad 158230 167744 177790 187962) (quad 198268 209074 220009 231077)) (n (quad 242618 254286 266091 278337) (quad 290713 303225 316151 329205))) (n (n (quad 342399 355975 369682 383528) (quad 397729 412059 426532 441328)) (n (quad 456256 471326 486692 502188) (quad 517830 533736 549775 565959))))) (n (n (n (n (quad 582380 598932 615633 632539) (quad 649579 666767 684133 701631)) (n (quad 719281 737077 755008 773090) (quad 791291 809626 828086 846664))) (n (n (quad 865350 884161 903064 922075) (quad 941186 960389 979676 999040)) (n (quad 1018474 1037971 1057525 1077130) (quad 1096780 1116470 1136195 1155950)))) (n (n (n (quad 1175731 1195534 1215355 1235191) (quad 1255039 1274896 1294760 1314629)) (n (quad 1334501 1354375 1374250 1394125) (quad 1414000 1433875 1453750 1473625))) (quadraticTree 4 1493500 19875 0)))) (quadraticTree 7 1811500 19875 0)) (quadraticTree 8 4355500 19875 0)) (quadraticTree 9 9443500 19875 0))
def tailRank_53_24 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9089 10437) (quad 11927 13569 15370 17341)))) (n (n (n (quad 19489 21825 24356 27094) (quad 30045 33221 36629 40280)) (n (quad 44181 48344 52775 57486) (quad 62484 67780 73381 79299))) (n (n (quad 85540 92116 99034 106305) (quad 113936 121939 130320 139091)) (n (quad 148259 157835 167826 178244) (quad 189095 200391 212139 224350))))) (n (n (n (n (quad 237031 250194 263845 277996) (quad 292654 307830 323531 339769)) (n (quad 356550 373886 391784 410255) (quad 429306 448948 469188 490036))) (n (n (quad 511500 533589 556311 579675) (quad 603689 628361 653699 679710)) (n (quad 706401 733779 761850 790620) (quad 820095 850280 881180 912800)))) (n (n (n (quad 945144 978216 1012020 1046559) (quad 1081836 1117854 1154615 1192121)) (n (quad 1230374 1269375 1309125 1349625) (quad 1390875 1432875 1475625 1519125))) (quadraticTree 4 1563375 45000 750)))) (quadraticTree 7 2373375 57000 750)) (quadraticTree 8 15765375 153000 750)) (quadraticTree 9 79413375 345000 750))
theorem rank_eq_53_24 : buildWUTables 53 24 = (baseRank_53_24, tailRank_53_24) := by
  decide +kernel
private theorem baseStats_53_24 : tailBase 53 24 = (19875, 732500, 601100, 29305250) := by decide +kernel
private theorem plateStats_53_24 : tailPlate 53 24 = (750, 26275) := by decide +kernel
theorem groupStats_150_53_24 : statsWU 150 53 24 = (93375, 8192750, 3176050, 845339000) :=
  statsWU_of_cached (by decide) baseStats_53_24 plateStats_53_24 (by decide +kernel)
theorem groupStats_151_53_24 : statsWU 151 53 24 = (94125, 8306000, 3202325, 862439750) :=
  statsWU_of_cached (by decide) baseStats_53_24 plateStats_53_24 (by decide +kernel)
theorem groupStats_154_53_24 : statsWU 154 53 24 = (96375, 8650250, 3281150, 915111500) :=
  statsWU_of_cached (by decide) baseStats_53_24 plateStats_53_24 (by decide +kernel)
theorem groupStats_178_53_24 : statsWU 178 53 24 = (114375, 11647250, 3911750, 1414974500) :=
  statsWU_of_cached (by decide) baseStats_53_24 plateStats_53_24 (by decide +kernel)
theorem groupStats_197_53_24 : statsWU 197 53 24 = (128625, 14326250, 4410975, 1919054000) :=
  statsWU_of_cached (by decide) baseStats_53_24 plateStats_53_24 (by decide +kernel)
theorem groupStats_198_53_24 : statsWU 198 53 24 = (129375, 14474750, 4437250, 1948457000) :=
  statsWU_of_cached (by decide) baseStats_53_24 plateStats_53_24 (by decide +kernel)
theorem groupStats_199_53_24 : statsWU 199 53 24 = (130125, 14624000, 4463525, 1978157750) :=
  statsWU_of_cached (by decide) baseStats_53_24 plateStats_53_24 (by decide +kernel)
theorem groupStats_200_53_24 : statsWU 200 53 24 = (130875, 14774000, 4489800, 2008157750) :=
  statsWU_of_cached (by decide) baseStats_53_24 plateStats_53_24 (by decide +kernel)
theorem groupStats_201_53_24 : statsWU 201 53 24 = (131625, 14924750, 4516075, 2038458500) :=
  statsWU_of_cached (by decide) baseStats_53_24 plateStats_53_24 (by decide +kernel)
theorem groupStats_202_53_24 : statsWU 202 53 24 = (132375, 15076250, 4542350, 2069061500) :=
  statsWU_of_cached (by decide) baseStats_53_24 plateStats_53_24 (by decide +kernel)
theorem groupStats_203_53_24 : statsWU 203 53 24 = (133125, 15228500, 4568625, 2099968250) :=
  statsWU_of_cached (by decide) baseStats_53_24 plateStats_53_24 (by decide +kernel)

def baseRank_54_27 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 783 1592 2426) (quad 4039 5701 7410 9891)) (n (quad 12441 15057 18435 21899) (quad 25445 29740 34135 38625))) (n (n (quad 43848 49182 54621 60774) (quad 67046 73430 80506 87706)) (n (quad 95022 103005 111114 119340) (quad 128205 137196 146304 156023)))) (n (n (n (quad 165868 175830 186375 197046) (quad 207834 219177 230646 242232)) (n (quad 254345 266584 278940 291795) (quad 304776 317874 331443 345138))) (n (n (quad 358950 373205 387586 402084) (quad 416997 432036 447192 462735)) (n (quad 478404 494190 510335 526606) (quad 542994 559713 576558 593520))))) (n (n (n (n (quad 610785 628176 645684 663467) (quad 681376 699402 717675 736074)) (n (quad 754590 773325 792186 811164) (quad 830333 849628 869040 888615))) (n (n (quad 908316 928134 948087 968166) (quad 988362 1008666 1029070 1049566)) (n (quad 1070146 1090803 1111530 1132320) (quad 1153167 1174065 1195008 1215991)))) (n (n (n (quad 1237009 1258057 1279131 1300227) (quad 1321341 1342470 1363611 1384761)) (n (quad 1405918 1427080 1448245 1469412) (quad 1490580 1511748 1532916 1554084))) (quadraticTree 4 1575252 21168 0)))) (quadraticTree 7 1913940 21168 0)) (quadraticTree 8 4623444 21168 0)) (quadraticTree 9 10042452 21168 0))
def tailRank_54_27 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13584 15396 17381)))) (n (n (n (quad 19548 21906 24465 27234) (quad 30222 33439 36894 40596)) (n (quad 44555 48780 53280 58065) (quad 63144 68526 74221 80238))) (n (n (quad 86586 93275 100314 107712) (quad 115479 123624 132156 141085)) (n (quad 150420 160170 170345 180954) (quad 192006 203511 215478 227916))))) (n (n (n (n (quad 240835 254244 268152 282569) (quad 297504 312966 328965 345510)) (n (quad 362610 380275 398514 417336) (quad 436751 456768 477396 498645))) (n (n (quad 520524 543042 566209 590034) (quad 614526 639694 665546 692090)) (n (quad 719334 747285 775950 805336) (quad 835449 866295 897880 930209)))) (n (n (n (quad 963287 997119 1031709 1067061) (quad 1103179 1140066 1177725 1216159)) (n (quad 1255370 1295360 1336131 1377684) (quad 1420020 1463140 1507044 1551732))) (quadraticTree 4 1597204 46256 784)))) (quadraticTree 7 2431380 58800 784)) (quadraticTree 8 16330132 159152 784)) (quadraticTree 9 82662804 359856 784))
theorem rank_eq_54_27 : buildWUTables 54 27 = (baseRank_54_27, tailRank_54_27) := by
  decide +kernel
private theorem baseStats_54_27 : tailBase 54 27 = (21168, 795564, 656334, 32441724) := by decide +kernel
private theorem plateStats_54_27 : tailPlate 54 27 = (784, 28098) := by decide +kernel
theorem groupStats_204_54_27 : statsWU 204 54 27 = (139552, 16067100, 4899132, 2227399468) :=
  statsWU_of_cached (by decide) baseStats_54_27 plateStats_54_27 (by decide +kernel)
theorem groupStats_209_54_27 : statsWU 209 54 27 = (143472, 16878540, 5039622, 2395375388) :=
  statsWU_of_cached (by decide) baseStats_54_27 plateStats_54_27 (by decide +kernel)
theorem groupStats_210_54_27 : statsWU 210 54 27 = (144256, 17043180, 5067720, 2429949788) :=
  statsWU_of_cached (by decide) baseStats_54_27 plateStats_54_27 (by decide +kernel)

def baseRank_55_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 811 1648 2511) (quad 4181 5900 7668 10236)) (n (quad 12873 15579 19075 22657) (quad 26325 30770 35315 39960))) (n (n (quad 45366 50883 56511 62881) (quad 69370 75978 83306 90758)) (n (quad 98334 106605 115002 123525) (quad 132715 142031 151473 161554)))) (n (n (n (quad 171760 182093 193036 204104) (quad 215299 227076 238977 251006)) (n (quad 263588 276294 289128 302487) (quad 315969 329580 343687 357917))) (n (n (quad 372276 387103 402052 417131) (quad 432649 448289 464059 480240)) (n (quad 496542 512975 529790 546726) (quad 563793 581214 598755 616428))))) (n (n (n (n (quad 634426 652544 670794 689341) (quad 708007 726806 745873 765059)) (n (quad 784378 803937 823614 843425) (quad 863447 883587 903861 924318))) (n (n (quad 944892 965601 986464 1007444) (quad 1028559 1049800 1071158 1092624)) (n (quad 1114190 1135848 1157590 1179409) (quad 1201298 1223250 1245259 1267319)))) (n (n (n (quad 1289424 1311569 1333749 1355959) (quad 1378195 1400453 1422729 1445020)) (n (quad 1467323 1489635 1511954 1534278) (quad 1556605 1578934 1601264 1623594))) (quadraticTree 4 1645924 22330 0)))) (quadraticTree 7 2003204 22330 0)) (quadraticTree 8 4861444 22330 0)) (quadraticTree 9 10577924 22330 0))
def tailRank_55_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13584 15397 17383)))) (n (n (n (quad 19552 21913 24476 27250) (quad 30245 33470 36935 40649)) (n (quad 44622 48863 53382 58188) (quad 63291 68700 74425 80475))) (n (n (quad 86860 93589 100672 108118) (quad 115937 124138 132731 141725)) (n (quad 151130 160955 171210 181904) (quad 193047 204648 216717 229263))))) (n (n (n (n (quad 242296 255825 269860 284410) (quad 299485 315094 331247 347953)) (n (quad 365222 383063 401486 420500) (quad 440115 460340 481185 502659))) (n (n (quad 524772 547533 570952 595038) (quad 619801 645250 671394 698242)) (n (quad 725802 754082 783090 812833) (quad 843318 874552 906541 939291)))) (n (n (n (quad 972808 1007097 1042163 1078011) (quad 1114645 1152069 1190287 1229302)) (n (quad 1269117 1309735 1351158 1393388) (quad 1436427 1480276 1524936 1570408))) (quadraticTree 4 1616692 47096 812)))) (quadraticTree 7 2467668 60088 812)) (quadraticTree 8 16758868 164024 812)) (quadraticTree 9 85252692 371896 812))
theorem rank_eq_55_30 : buildWUTables 55 30 = (baseRank_55_30, tailRank_55_30) := by
  decide +kernel
private theorem baseStats_55_30 : tailBase 55 30 = (22330, 855036, 705222, 35520534) := by decide +kernel
private theorem plateStats_55_30 : tailPlate 55 30 = (812, 29638) := by decide +kernel
theorem groupStats_184_55_30 : statsWU 184 55 30 = (127890, 13469456, 4558162, 1691598594) :=
  statsWU_of_cached (by decide) baseStats_55_30 plateStats_55_30 (by decide +kernel)

def baseRank_72_32 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1352 2735 4156) (quad 6918 9746 12641 16869)) (n (quad 21190 25609 31346 37204) (quad 43185 50469 57897 65472))) (n (n (quad 74331 83355 92547 103001) (quad 113638 124461 136521 148779)) (n (quad 161238 174906 188784 202875) (quad 218144 233632 249342 266196)))) (n (n (n (quad 283275 300582 318997 337641) (quad 356519 376467 396649 417068)) (n (quad 438521 460209 482140 505064) (quad 528228 551635 575999 600601))) (n (n (quad 625452 651216 677223 703477) (quad 730608 757979 785603 814060)) (n (quad 842762 871715 901465 931457) (quad 961706 992708 1023957 1055461))))) (n (n (n (n (quad 1087682 1120147 1152873 1186272) (quad 1219920 1253827 1288371 1323161)) (n (quad 1358216 1393864 1429763 1465925) (quad 1502644 1539611 1576847 1614596))) (n (n (quad 1652598 1690867 1729613 1768609) (quad 1807878 1847580 1887537 1927765)) (n (quad 1968390 2009267 2050421 2091928) (quad 2133692 2175731 2218087 2260697)))) (n (n (n (quad 2303588 2346752 2390175 2433877) (quad 2477816 2522012 2566452 2611127)) (n (quad 2656024 2701164 2746504 2792065) (quad 2837835 2883804 2929960 2976325))) (n (n (quad 3022855 3069572 3116465 3163523) (quad 3210736 3258094 3305587 3353206)) (n (quad 3400942 3448786 3496730 3544766) (quad 3592886 3641083 3689350 3737680)))))) (n (n (n (n (n (quad 3786067 3834505 3882988 3931511) (quad 3980069 4028657 4077271 4125907)) (n (quad 4174561 4223230 4271911 4320601) (quad 4369298 4418000 4466705 4515412))) (quadraticTree 4 4564120 48708 0)) (quadraticTree 5 5343448 48708 0)) (quadraticTree 6 6902104 48708 0))) (quadraticTree 8 10019416 48708 0)) (quadraticTree 9 22488664 48708 0))
def tailRank_72_32 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24530 27336) (quad 30373 33654 37189 40991)) (n (quad 45070 49440 54110 59095) (quad 64404 70052 76048 82408))) (n (n (quad 89140 96261 103779 111710) (quad 120063 128854 138091 147791)) (n (quad 157962 168620 179774 191440) (quad 203626 216349 229617 243446))))) (n (n (n (n (quad 257845 272830 288409 304599) (quad 321408 338852 356940 375688)) (n (quad 395104 415205 435999 457502) (quad 479723 502678 526375 550831))) (n (n (quad 576054 602060 628858 656464) (quad 684886 714141 744237 775190)) (n (quad 807009 839710 873301 907799) (quad 943212 979556 1016840 1055080)))) (n (n (n (quad 1094284 1134469 1175643 1217822) (quad 1261015 1305237 1350497 1396810)) (n (quad 1444185 1492636 1542173 1592809) (quad 1644554 1697421 1751420 1806563))) (n (n (quad 1862861 1920325 1978966 2038795) (quad 2099822 2162057 2225510 2290190)) (n (quad 2356106 2423267 2491681 2561356) (quad 2632300 2704520 2778023 2852816)))))) (n (n (n (n (n (quad 2928905 3006296 3084995 3165007) (quad 3246337 3328990 3412970 3498281)) (n (quad 3584927 3672911 3762236 3852905) (quad 3944920 4038283 4132996 4229060))) (quadraticTree 4 4326476 98769 1353)) (quadraticTree 5 6069140 120417 1353)) (quadraticTree 6 10593572 163713 1353))) (quadraticTree 8 23798852 250305 1353)) (quadraticTree 9 132038852 596673 1353))
theorem rank_eq_72_32 : buildWUTables 72 32 = (baseRank_72_32, tailRank_72_32) := by
  decide +kernel
private theorem baseStats_72_32 : tailBase 72 32 = (48708, 2449832, 2005300, 133591612) := by decide +kernel
private theorem plateStats_72_32 : tailPlate 72 32 = (1353, 64372) := by decide +kernel
theorem groupStats_181_72_32 : statsWU 181 72 32 = (197538, 21276827, 9086220, 2665264327) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_182_72_32 : statsWU 182 72 32 = (198891, 21523073, 9150592, 2710081099) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_183_72_32 : statsWU 183 72 32 = (200244, 21770672, 9214964, 2755391716) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_184_72_32 : statsWU 184 72 32 = (201597, 22019624, 9279336, 2801198884) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_185_72_32 : statsWU 185 72 32 = (202950, 22269929, 9343708, 2847505309) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_186_72_32 : statsWU 186 72 32 = (204303, 22521587, 9408080, 2894313697) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_187_72_32 : statsWU 187 72 32 = (205656, 22774598, 9472452, 2941626754) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_189_72_32 : statsWU 189 72 32 = (208362, 23284679, 9601196, 3037777699) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_190_72_32 : statsWU 190 72 32 = (209715, 23541749, 9665568, 3086620999) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_191_72_32 : statsWU 191 72 32 = (211068, 23800172, 9729940, 3135979792) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_192_72_32 : statsWU 192 72 32 = (212421, 24059948, 9794312, 3185856784) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_193_72_32 : statsWU 193 72 32 = (213774, 24321077, 9858684, 3236254681) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_194_72_32 : statsWU 194 72 32 = (215127, 24583559, 9923056, 3287176189) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_196_72_32 : statsWU 196 72 32 = (217833, 25112582, 10051800, 3390600862) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_197_72_32 : statsWU 197 72 32 = (219186, 25379123, 10116172, 3443109439) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_198_72_32 : statsWU 198 72 32 = (220539, 25647017, 10180544, 3496152451) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_199_72_32 : statsWU 199 72 32 = (221892, 25916264, 10244916, 3549732604) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_200_72_32 : statsWU 200 72 32 = (223245, 26186864, 10309288, 3603852604) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_241_72_32 : statsWU 241 72 32 = (278718, 38446397, 12948540, 6320975617) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_242_72_32 : statsWU 242 72 32 = (280071, 38773823, 13012912, 6400212709) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_247_72_32 : statsWU 247 72 32 = (286836, 40431248, 13334772, 6806295364) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_248_72_32 : statsWU 248 72 32 = (288189, 40766792, 13399144, 6889510276) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_249_72_32 : statsWU 249 72 32 = (289542, 41103689, 13463516, 6973397629) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_250_72_32 : statsWU 250 72 32 = (290895, 41441939, 13527888, 7057960129) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_251_72_32 : statsWU 251 72 32 = (292248, 41781542, 13592260, 7143200482) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)

def baseRank_73_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1403 2840 4313) (quad 7183 10120 13125 17519)) (n (quad 22010 26598 32564 38654) (quad 44867 52444 60169 68040))) (n (n (quad 77258 86645 96198 107078) (quad 118145 129395 141949 154705)) (n (quad 167658 181889 196334 210987) (quad 226889 243014 259355 276913)))) (n (n (n (quad 294700 312708 331898 351320) (quad 370965 391755 412778 434026)) (n (quad 456380 478969 501782 525664) (quad 549780 574122 599493 625100))) (n (n (quad 650932 677756 704815 732101) (quad 760339 788814 817515 847131)) (n (quad 876983 907063 938018 969211) (quad 1000631 1032889 1065384 1098108))))) (n (n (n (n (quad 1131630 1165391 1199380 1234130) (quad 1269118 1304336 1340275 1376454)) (n (quad 1412862 1449954 1487285 1524847) (quad 1563053 1601500 1640177 1679461))) (n (n (quad 1718985 1758741 1799064 1839629) (quad 1880425 1921751 1963318 2005118)) (n (quad 2047408 2089941 2132706 2175924) (quad 2219384 2263078 2307185 2351536)))) (n (n (n (quad 2396120 2441080 2486283 2531721) (quad 2577495 2623514 2669767 2716319)) (n (quad 2763115 2810147 2857438 2904975) (quad 2952747 3000741 3048981 3097419))) (n (n (quad 3146079 3194949 3244017 3293272) (quad 3342703 3392299 3442050 3491946)) (n (quad 3541977 3592134 3642408 3692790) (quad 3743272 3793846 3844504 3895239)))))) (n (n (n (n (n (quad 3946044 3996912 4047837 4098813) (quad 4149834 4200895 4251991 4303117)) (n (quad 4354269 4405443 4456635 4507842) (quad 4559061 4610289 4661524 4712764))) (n (n (quad 4764007 4815252 4866498 4917744) (quad 4968990 5020236 5071482 5122728)) (n (quad 5173974 5225220 5276466 5327712) (quad 5378958 5430204 5481450 5532696)))) (quadraticTree 5 5583942 51246 0)) (quadraticTree 6 7223814 51246 0))) (quadraticTree 8 10503558 51246 0)) (quadraticTree 9 23622534 51246 0))
def tailRank_73_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33669 37216 41033)) (n (quad 45134 49530 54235 59260) (quad 64619 70323 76386 82819))) (n (n (quad 89636 96848 104469 112510) (quad 120985 129905 139284 149133)) (n (quad 159466 170294 181631 193488) (quad 205879 218815 232310 246375))))) (n (n (n (n (quad 261024 276268 292121 308594) (quad 325701 343453 361864 380945)) (n (quad 400710 421170 442339 464228) (quad 486851 510219 534346 559243))) (n (n (quad 584924 611400 638685 666790) (quad 695729 725513 756156 787669)) (n (quad 820066 853358 887559 922680) (quad 958735 995735 1033694 1072623)))) (n (n (n (quad 1112536 1153444 1195361 1238298) (quad 1282269 1327285 1373360 1420505)) (n (quad 1468734 1518058 1568491 1620044) (quad 1672731 1726563 1781553 1837713))) (n (n (quad 1895055 1953591 2013333 2074292) (quad 2136479 2199905 2264580 2330514)) (n (quad 2397717 2466198 2535966 2607030) (quad 2679398 2753078 2828078 2904405)))))) (n (n (n (n (n (quad 2982066 3061068 3141417 3223119) (quad 3306180 3390605 3476399 3563567)) (n (quad 3652113 3742041 3833355 3926058) (quad 4020153 4115643 4212530 4310816))) (n (n (quad 4410503 4511592 4614084 4717980) (quad 4823280 4929984 5038092 5147604)) (n (quad 5258520 5370840 5484564 5599692) (quad 5716224 5834160 5953500 6074244)))) (quadraticTree 5 6196392 123552 1404)) (quadraticTree 6 10846440 168480 1404))) (quadraticTree 8 24459624 258336 1404)) (quadraticTree 9 136420200 617760 1404))
theorem rank_eq_73_35 : buildWUTables 73 35 = (baseRank_73_35, tailRank_73_35) := by
  decide +kernel
private theorem baseStats_73_35 : tailBase 73 35 = (51246, 2615418, 2154324, 144648504) := by decide +kernel
private theorem plateStats_73_35 : tailPlate 73 35 = (1404, 68046) := by decide +kernel
theorem groupStats_176_73_35 : statsWU 176 73 35 = (197262, 20794410, 9231108, 2539529928) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_177_73_35 : statsWU 177 73 35 = (198666, 21042918, 9299154, 2583515844) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_190_73_35 : statsWU 190 73 35 = (216918, 24401286, 10183752, 3201711084) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_192_73_35 : statsWU 192 73 35 = (219726, 24939018, 10319844, 3304687464) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_195_73_35 : statsWU 195 73 35 = (223938, 25756146, 10523982, 3463213104) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_196_73_35 : statsWU 196 73 35 = (225342, 26031330, 10592028, 3517149168) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_199_73_35 : statsWU 199 73 35 = (229554, 26865306, 10796166, 3682279224) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_200_73_35 : statsWU 200 73 35 = (230958, 27146106, 10864212, 3738439224) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_202_73_35 : statsWU 202 73 35 = (233766, 27711918, 11000304, 3852451044) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_203_73_35 : statsWU 203 73 35 = (235170, 27996930, 11068350, 3910308480) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_206_73_35 : statsWU 206 73 35 = (239382, 28860390, 11272488, 4087320588) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_207_73_35 : statsWU 207 73 35 = (240786, 29151018, 11340534, 4147480584) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_234_73_35 : statsWU 234 73 35 = (278694, 37528686, 13177776, 6001244964) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_236_73_35 : statsWU 236 73 35 = (281502, 38189970, 13313868, 6156978048) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_237_73_35 : statsWU 237 73 35 = (282906, 38522718, 13381914, 6235839324) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_238_73_35 : statsWU 238 73 35 = (284310, 38856870, 13449960, 6315367500) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_239_73_35 : statsWU 239 73 35 = (285714, 39192426, 13518006, 6395565384) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_240_73_35 : statsWU 240 73 35 = (287118, 39529386, 13586052, 6476435784) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_241_73_35 : statsWU 241 73 35 = (288522, 39867750, 13654098, 6557981508) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_242_73_35 : statsWU 242 73 35 = (289926, 40207518, 13722144, 6640205364) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_244_73_35 : statsWU 244 73 35 = (292734, 40891266, 13858236, 6806698704) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_245_73_35 : statsWU 245 73 35 = (294138, 41235246, 13926282, 6890973804) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_246_73_35 : statsWU 246 73 35 = (295542, 41580630, 13994328, 6975938268) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_247_73_35 : statsWU 247 73 35 = (296946, 41927418, 14062374, 7061594904) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_248_73_35 : statsWU 248 73 35 = (298350, 42275610, 14130420, 7147946520) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_249_73_35 : statsWU 249 73 35 = (299754, 42625206, 14198466, 7234995924) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_250_73_35 : statsWU 250 73 35 = (301158, 42976206, 14266512, 7322745924) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_262_73_35 : statsWU 262 73 35 = (318006, 47297718, 15083064, 8431414524) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_263_73_35 : statsWU 263 73 35 = (319410, 47666970, 15151110, 8528527800) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_264_73_35 : statsWU 264 73 35 = (320814, 48037626, 15219156, 8626380984) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_265_73_35 : statsWU 265 73 35 = (322218, 48409686, 15287202, 8724976884) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_266_73_35 : statsWU 266 73 35 = (323622, 48783150, 15355248, 8824318308) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_267_73_35 : statsWU 267 73 35 = (325026, 49158018, 15423294, 8924408064) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_268_73_35 : statsWU 268 73 35 = (326430, 49534290, 15491340, 9025248960) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_269_73_35 : statsWU 269 73 35 = (327834, 49911966, 15559386, 9126843804) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)

def baseRank_74_38 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1443 2922 4436) (quad 7389 10411 13500 18021)) (n (quad 22641 27357 33495 39759) (quad 46145 53940 61885 69975))) (n (n (quad 79458 89112 98931 110124) (quad 121506 133070 145986 159106)) (n (quad 172422 187065 201924 216990) (quad 233355 249945 266750 284823)))) (n (n (n (quad 303127 321651 341409 361401) (quad 381615 403026 424671 446538)) (n (quad 469564 492824 516306 540909) (quad 565746 590805 616947 643323))) (n (n (quad 669921 697564 725441 753540) (quad 782646 811986 841548 872079)) (n (quad 902844 933831 965749 997901) (quad 1030275 1063542 1097043 1130766))))) (n (n (n (n (quad 1165344 1200156 1235190 1271041) (quad 1307126 1343433 1380519 1417839)) (n (quad 1455381 1493664 1532181 1570920) (quad 1610362 1650038 1689936 1730499))) (n (n (quad 1771296 1812315 1853961 1895841) (quad 1937943 1980634 2023559 2066706)) (n (quad 2110404 2154336 2198490 2243157) (quad 2288058 2333181 2378779 2424611)))) (n (n (n (quad 2470665 2517156 2563881 2610828) (quad 2658174 2705754 2753556 2801719)) (n (quad 2850116 2898735 2947677 2996853) (quad 3046251 3095934 3145851 3195990))) (n (n (quad 3246376 3296996 3347838 3398890) (quad 3450140 3501577 3553190 3604968)) (n (quad 3656901 3708979 3761192 3813531) (quad 3865987 3918551 3971215 4023971)))))) (n (n (n (n (n (quad 4076811 4129728 4182715 4235765) (quad 4288872 4342030 4395233 4448476)) (n (quad 4501754 4555062 4608396 4661752) (quad 4715126 4768515 4821916 4875326))) (n (n (quad 4928743 4982165 5035590 5089017) (quad 5142445 5195873 5249301 5302729)) (n (quad 5356157 5409585 5463013 5516441) (quad 5569869 5623297 5676725 5730153)))) (quadraticTree 5 5783581 53428 0)) (quadraticTree 6 7493277 53428 0))) (quadraticTree 8 10912669 53428 0)) (quadraticTree 9 24590237 53428 0))
def tailRank_74_38 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41040)) (n (quad 45146 49550 54264 59301) (quad 64674 70395 76477 82933))) (n (n (quad 89775 97016 104669 112746) (quad 121260 130224 139650 149551)) (n (quad 159940 170829 182231 194159) (quad 206625 219642 233223 247380))))) (n (n (n (n (quad 262126 277474 293436 310025) (quad 327254 345135 363681 382905)) (n (quad 402819 423436 444769 466830) (quad 489632 513188 537510 562611))) (n (n (quad 588504 615201 642715 671059) (quad 700245 730286 761195 792984)) (n (quad 825666 859254 893760 929197) (quad 965578 1002915 1041221 1080509)))) (n (n (n (quad 1120791 1162080 1204389 1247730) (quad 1292116 1337560 1384074 1431671)) (n (quad 1480364 1530165 1581087 1633143) (quad 1686345 1740706 1796239 1852956))) (n (n (quad 1910870 1969994 2030340 2091920) (quad 2154746 2218829 2284180 2350810)) (n (quad 2418729 2487947 2558474 2630319) (quad 2703491 2777999 2853851 2931055)))))) (n (n (n (n (n (quad 3009619 3089550 3170855 3253541) (quad 3337614 3423080 3509945 3598214)) (n (quad 3687892 3778984 3871494 3965426) (quad 4060784 4157571 4255790 4355444))) (n (n (quad 4456535 4559065 4663036 4768449) (quad 4875305 4983605 5093349 5204537)) (n (quad 5317169 5431245 5546765 5663729) (quad 5782137 5901989 6023285 6146025)))) (quadraticTree 5 6270209 125628 1444)) (quadraticTree 6 11006529 171836 1444))) (quadraticTree 8 24915137 264252 1444)) (quadraticTree 9 139695809 633916 1444))
theorem rank_eq_74_38 : buildWUTables 74 38 = (baseRank_74_38, tailRank_74_38) := by
  decide +kernel
private theorem baseStats_74_38 : tailBase 74 38 = (53428, 2764899, 2279829, 155034699) := by decide +kernel
private theorem plateStats_74_38 : tailPlate 74 38 = (1444, 71003) := by decide +kernel
theorem groupStats_249_74_38 : statsWU 249 74 38 = (307572, 43809155, 14776357, 7439691243) :=
  statsWU_of_cached (by decide) baseStats_74_38 plateStats_74_38 (by decide +kernel)
theorem groupStats_265_74_38 : statsWU 265 74 38 = (330676, 49758435, 15912405, 8972121803) :=
  statsWU_of_cached (by decide) baseStats_74_38 plateStats_74_38 (by decide +kernel)
theorem groupStats_266_74_38 : statsWU 266 74 38 = (332120, 50142539, 15983408, 9074293467) :=
  statsWU_of_cached (by decide) baseStats_74_38 plateStats_74_38 (by decide +kernel)
theorem groupStats_267_74_38 : statsWU 267 74 38 = (333564, 50528087, 16054411, 9177234783) :=
  statsWU_of_cached (by decide) baseStats_74_38 plateStats_74_38 (by decide +kernel)

def baseRank_75_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1481 2998 4551) (quad 7581 10680 13848 18486)) (n (quad 23223 28059 34355 40777) (quad 47325 55320 63465 71760))) (n (n (quad 81486 91383 101451 112931) (quad 124600 136458 149706 163158)) (n (quad 176814 191835 207072 222525) (quad 239315 256330 273570 292116)))) (n (n (n (quad 310893 329901 350181 370695) (quad 391443 413426 435643 458095)) (n (quad 481743 505625 529742 555017) (quad 580525 606269 633132 660228))) (n (n (quad 687560 715973 744618 773500) (quad 803424 833580 863973 895370)) (n (quad 926998 958864 991695 1024757) (quad 1058057 1092284 1126741 1161437))))) (n (n (n (n (quad 1197021 1232835 1268888 1305791) (quad 1342923 1380295 1418478 1456890)) (n (quad 1495542 1534967 1574620 1614514) (quad 1655142 1695998 1737095 1778888))) (n (n (quad 1820908 1863170 1906089 1949235) (quad 1992623 2036630 2080863 2125339)) (n (quad 2170395 2215677 2261202 2307269) (quad 2353561 2400097 2447136 2494400)))) (n (n (n (quad 2541908 2589881 2638078 2686520) (quad 2735388 2784480 2833817 2883542)) (n (quad 2933490 2983684 3034227 3084993) (quad 3136005 3187328 3238873 3290665))) (n (n (quad 3342729 3395015 3447548 3500315) (quad 3553304 3606503 3659900 3713484)) (n (quad 3767244 3821169 3875249 3929474) (quad 3983834 4038320 4092923 4147634)))))) (n (n (n (n (n (quad 4202445 4257348 4312335 4367399) (quad 4422533 4477730 4532984 4588289)) (n (quad 4643639 4699029 4754454 4809909) (quad 4865390 4920893 4976414 5031950))) (n (n (quad 5087498 5143055 5198619 5254188) (quad 5309760 5365334 5420909 5476484)) (n (quad 5532059 5587634 5643209 5698784) (quad 5754359 5809934 5865509 5921084)))) (quadraticTree 5 5976659 55575 0)) (quadraticTree 6 7755059 55575 0))) (quadraticTree 8 11311859 55575 0)) (quadraticTree 9 25539059 55575 0))
def tailRank_75_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41040)) (n (quad 45147 49552 54268 59308) (quad 64685 70411 76500 82964))) (n (n (quad 89816 97069 104736 112829) (quad 121362 130347 139797 149725)) (n (quad 160144 171066 182505 194473) (quad 206983 220048 233681 247894))))) (n (n (n (n (quad 262701 278114 294146 310810) (quad 328119 346085 364722 384042)) (n (quad 404058 424783 446230 468411) (quad 491340 515029 539491 564739))) (n (n (quad 590786 617644 645327 673847) (quad 703217 733450 764559 796556)) (n (quad 829455 863268 898008 933688) (quad 970321 1007919 1046496 1086064)))) (n (n (n (quad 1126636 1168225 1210844 1254505) (quad 1299222 1345007 1391873 1439833)) (n (quad 1488900 1539086 1590405 1642869) (quad 1696491 1751284 1807261 1864434))) (n (n (quad 1922817 1982422 2043262 2105350) (quad 2168698 2233318 2299222 2366421)) (n (quad 2434926 2504748 2575897 2648383) (quad 2722216 2797405 2873959 2951887)))))) (n (n (n (n (n (quad 3031197 3111897 3193995 3277498) (quad 3362413 3448747 3536506 3625696)) (n (quad 3716323 3808392 3901908 3996876) (quad 4093300 4191184 4290532 4391347))) (n (n (quad 4493632 4597390 4702623 4809333) (quad 4917522 5027191 5138341 5250973)) (n (quad 5365087 5480683 5597761 5716321) (quad 5836363 5957887 6080893 6205381)))) (quadraticTree 5 6331351 127452 1482)) (quadraticTree 6 11144887 174876 1482))) (quadraticTree 8 25324663 269724 1482)) (quadraticTree 9 142746487 649116 1482))
theorem rank_eq_75_41 : buildWUTables 75 41 = (baseRank_75_41, tailRank_75_41) := by
  decide +kernel
private theorem baseStats_75_41 : tailBase 75 41 = (55575, 2915341, 2403557, 165699209) := by decide +kernel
private theorem plateStats_75_41 : tailPlate 75 41 = (1482, 73853) := by decide +kernel
theorem groupStats_257_75_41 : statsWU 257 75 41 = (326781, 47935537, 15918656, 8395897289) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_258_75_41 : statsWU 258 75 41 = (328263, 48317893, 15992509, 8494545137) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_259_75_41 : statsWU 259 75 41 = (329745, 48701731, 16066362, 8593959179) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_260_75_41 : statsWU 260 75 41 = (331227, 49087051, 16140215, 8694142379) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_261_75_41 : statsWU 261 75 41 = (332709, 49473853, 16214068, 8795097701) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_262_75_41 : statsWU 262 75 41 = (334191, 49862137, 16287921, 8896828109) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_263_75_41 : statsWU 263 75 41 = (335673, 50251903, 16361774, 8999336567) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_264_75_41 : statsWU 264 75 41 = (337155, 50643151, 16435627, 9102626039) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_265_75_41 : statsWU 265 75 41 = (338637, 51035881, 16509480, 9206699489) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_266_75_41 : statsWU 266 75 41 = (340119, 51430093, 16583333, 9311559881) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_267_75_41 : statsWU 267 75 41 = (341601, 51825787, 16657186, 9417210179) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_268_75_41 : statsWU 268 75 41 = (343083, 52222963, 16731039, 9523653347) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_269_75_41 : statsWU 269 75 41 = (344565, 52621621, 16804892, 9630892349) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_270_75_41 : statsWU 270 75 41 = (346047, 53021761, 16878745, 9738930149) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_271_75_41 : statsWU 271 75 41 = (347529, 53423383, 16952598, 9847769711) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_272_75_41 : statsWU 272 75 41 = (349011, 53826487, 17026451, 9957413999) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_273_75_41 : statsWU 273 75 41 = (350493, 54231073, 17100304, 10067865977) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)

def baseRank_92_43 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2199 4440 6728) (quad 11206 15770 20421 27254)) (n (quad 34211 41295 50548 59962) (quad 69539 81270 93196 105318))) (n (n (quad 119576 134060 148770 165595) (quad 182674 200006 219429 239131)) (n (quad 259110 281153 303497 326139) (quad 350815 375811 401123 428436)))) (n (n (n (quad 456085 484065 514010 544304) (quad 574941 607504 640426 673700)) (n (quad 708858 744382 780264 817985) (quad 856076 894529 934774 975393))) (n (n (quad 1016376 1059105 1102209 1145681) (quad 1190849 1236396 1282310 1329874)) (n (quad 1377815 1426127 1476037 1526328) (quad 1576988 1629200 1681791 1734755))))) (n (n (n (n (quad 1789219 1844066 1899284 1955956) (quad 2013009 2070437 2129267 2188482)) (n (quad 2248070 2309014 2370341 2432045) (quad 2495053 2558448 2622218 2687246))) (n (n (quad 2752659 2818451 2885449 2952836) (quad 3020600 3089524 3158835 3228527)) (n (quad 3299327 3370518 3442088 3514720) (quad 3587741 3661145 3735559 3810366)))) (n (n (n (quad 3885554 3961706 4038249 4115177) (quad 4193017 4271252 4349870 4429354)) (n (quad 4509231 4589495 4670573 4752048) (quad 4833908 4916536 4999559 5082971))) (n (n (quad 5167099 5251626 5336540 5422124) (quad 5508105 5594477 5681467 5768858)) (n (quad 5856638 5944990 6033741 6122885) (quad 6212549 6302616 6393074 6484006)))))) (n (n (n (n (n (quad 6575339 6667067 6759217 6851772) (quad 6944720 7038044 7131772 7225847)) (n (quad 7320297 7415106 7510261 7605746) (quad 7701590 7797735 7894210 7991000))) (n (n (quad 8088091 8185469 8283120 8381031) (quad 8479189 8577581 8676195 8775019)) (n (quad 8874041 8973250 9072635 9172185) (quad 9271890 9371740 9471725 9571836)))) (n (n (n (quad 9672064 9772400 9872836 9973364) (quad 10073976 10174665 10275424 10376246)) (n (quad 10477125 10578055 10679030 10780045) (quad 10881095 10982175 11083281 11184409))) (n (n (quad 11285555 11386716 11487889 11589071) (quad 11690260 11791454 11892651 11993850)) (n (quad 12095050 12196250 12297450 12398650) (quad 12499850 12601050 12702250 12803450))))) (quadraticTree 6 12904650 101200 0))) (quadraticTree 8 19381450 101200 0)) (quadraticTree 9 45288650 101200 0))
def tailRank_92_43 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70499 76633 83156))) (n (n (quad 90084 97431 105214 113446) (quad 122145 131324 141001 151189)) (n (quad 161907 173167 184988 197383) (quad 210370 223962 238178 253030))))) (n (n (n (n (quad 268537 284712 301573 319133) (quad 337411 356419 376176 396695)) (n (quad 417994 440086 462990 486718) (quad 511289 536716 563017 590205))) (n (n (quad 618299 647311 677260 708159) (quad 740026 772874 806722 841582)) (n (quad 877473 914408 952405 991477) (quad 1031643 1072915 1115312 1158847)))) (n (n (n (quad 1203538 1249398 1296446 1344694) (quad 1394161 1444860 1496809 1550021)) (n (quad 1604515 1660303 1717404 1775831) (quad 1835602 1896730 1959234 2023126))) (n (n (quad 2088425 2155144 2223301 2292909) (quad 2363987 2436547 2510608 2586183)) (n (quad 2663290 2741942 2822158 2903950) (quad 2987337 3072332 3158953 3247213)))))) (n (n (n (n (n (quad 3337131 3428719 3521996 3616975) (quad 3713674 3812106 3912289 4014236)) (n (quad 4117964 4223487 4330821 4439980) (quad 4550980 4663835 4778560 4895170))) (n (n (quad 5013679 5134101 5256450 5380739) (quad 5506981 5635189 5765375 5897551)) (n (quad 6031729 6167920 6306135 6446385) (quad 6588680 6733030 6879445 7027934)))) (n (n (n (quad 7178506 7331170 7485934 7642806) (quad 7801794 7962905 8126146 8291524)) (n (quad 8459045 8628715 8800540 8974525) (quad 9150675 9328995 9509489 9692161))) (n (n (quad 9877015 10064054 10253281 10444699) (quad 10638310 10834116 11032119 11232320)) (n (quad 11434720 11639320 11846120 12055120) (quad 12266320 12479720 12695320 12913120))))) (quadraticTree 6 13133120 222200 2200))) (quadraticTree 8 31789120 363000 2200)) (quadraticTree 9 196525120 926200 2200))
theorem rank_eq_92_43 : buildWUTables 92 43 = (baseRank_92_43, tailRank_92_43) := by
  decide +kernel
private theorem baseStats_92_43 : tailBase 92 43 = (101200, 6525750, 5365360, 455705250) := by decide +kernel
private theorem plateStats_92_43 : tailPlate 92 43 = (2200, 134310) := by decide +kernel
theorem groupStats_270_92_43 : statsWU 270 92 43 = (495000, 77803550, 29406850, 14408433050) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_271_92_43 : statsWU 271 92 43 = (497200, 78399750, 29541160, 14570003250) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_272_92_43 : statsWU 272 92 43 = (499400, 78998150, 29675470, 14732768050) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_273_92_43 : statsWU 273 92 43 = (501600, 79598750, 29809780, 14896731850) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_274_92_43 : statsWU 274 92 43 = (503800, 80201550, 29944090, 15061899050) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_275_92_43 : statsWU 275 92 43 = (506000, 80806550, 30078400, 15228274050) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_276_92_43 : statsWU 276 92 43 = (508200, 81413750, 30212710, 15395861250) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_280_92_43 : statsWU 280 92 43 = (517000, 83864550, 30749950, 16078420050) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_283_92_43 : statsWU 283 92 43 = (523600, 85725750, 31152880, 16603282850) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_286_92_43 : statsWU 286 92 43 = (530200, 87606750, 31555810, 17139372250) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_287_92_43 : statsWU 287 92 43 = (532400, 88238150, 31690120, 17320584050) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_288_92_43 : statsWU 288 92 43 = (534600, 88871750, 31824430, 17503060850) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_291_92_43 : statsWU 291 92 43 = (541200, 90785750, 32227360, 18058125250) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_294_92_43 : statsWU 294 92 43 = (547800, 92719550, 32630290, 18624733050) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_295_92_43 : statsWU 295 92 43 = (550000, 93368550, 32764600, 18816188050) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_296_92_43 : statsWU 296 92 43 = (552200, 94019750, 32898910, 19008943250) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_297_92_43 : statsWU 297 92 43 = (554400, 94673150, 33033220, 19203003050) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_298_92_43 : statsWU 298 92 43 = (556600, 95328750, 33167530, 19398371850) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_300_92_43 : statsWU 300 92 43 = (561000, 96646550, 33436150, 19793054050) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)

def baseRank_93_46 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2255 4555 6900) (quad 11496 16179 20949 27963)) (n (quad 35103 42369 51869 61531) (quad 71355 83400 95640 108075))) (n (n (quad 122715 137580 152670 169946) (quad 187474 205254 225198 245418)) (n (quad 265914 288549 311481 334710) (quad 360050 385705 411675 439725)))) (n (n (n (quad 468105 496815 527571 558669) (quad 590109 623558 657358 691509)) (n (quad 727629 764106 800940 839700) (quad 878820 918300 959660 1001380))) (n (n (quad 1043461 1087374 1131647 1176281) (quad 1222700 1269478 1316618 1365495)) (n (quad 1414731 1464329 1515617 1567263) (quad 1619272 1672923 1726932 1781304))))) (n (n (n (n (quad 1837271 1893595 1950283 2008518) (quad 2067110 2126066 2186522 2247334)) (n (quad 2308511 2371140 2434125 2497475) (quad 2562230 2627340 2692816 2759649))) (n (n (quad 2826837 2894391 2963255 3032473) (quad 3102058 3172905 3244106 3315674)) (n (quad 3388457 3461593 3535097 3609768) (quad 3684792 3760184 3836696 3913560)))) (n (n (n (quad 3990793 4069098 4147755 4226781) (quad 4306832 4387234 4468006 4549755)) (n (quad 4631855 4714325 4797725 4881475) (quad 4965596 5050599 5135952 5221676))) (n (n (quad 5308235 5395143 5482423 5570490) (quad 5658906 5747694 5837222 5927098)) (n (quad 6017347 6108288 6199577 6291239) (quad 6383546 6476200 6569228 6662853)))))) (n (n (n (n (n (quad 6756825 6851171 6946067 7041309) (quad 7136926 7233045 7329510 7426350)) (n (quad 7523645 7621285 7719301 7817724) (quad 7916492 8015636 8115140 8214989))) (n (n (quad 8315168 8415662 8516457 8617539) (quad 8718894 8820509 8922371 9024467)) (n (quad 9126785 9229313 9332039 9434952) (quad 9538041 9641295 9744704 9848258)))) (n (n (n (quad 9951947 10055762 10159694 10263734) (quad 10367874 10472106 10576422 10680815)) (n (quad 10785278 10889804 10994387 11099021) (quad 11203700 11308419 11413173 11517957))) (n (n (quad 11622767 11727599 11832449 11937314) (quad 12042191 12147077 12251970 12356868)) (n (quad 12461769 12566672 12671576 12776480) (quad 12881384 12986288 13091192 13196096))))) (quadraticTree 6 13301000 104904 0))) (quadraticTree 8 20014856 104904 0)) (quadraticTree 9 46870280 104904 0))
def tailRank_93_46 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90099 97458 105256 113509) (quad 122233 131444 141157 151389)) (n (quad 162155 173471 185353 197817) (quad 210878 224553 238857 253806))))) (n (n (n (n (quad 269416 285703 302682 320370) (quad 338782 357934 377842 398522)) (n (quad 419989 442260 465350 489275) (quad 514051 539694 566219 593643))) (n (n (quad 621981 651249 681463 712639) (quad 744792 777939 812095 847276)) (n (quad 883498 920777 959128 998568) (quad 1039112 1080776 1123576 1167528)))) (n (n (n (quad 1212647 1258950 1306452 1355169) (quad 1405117 1456312 1508769 1562505)) (n (quad 1617535 1673875 1731541 1790549) (quad 1850914 1912653 1975781 2040314))) (n (n (quad 2106268 2173659 2242502 2312814) (quad 2384610 2457906 2532718 2609062)) (n (quad 2686953 2766408 2847442 2930071) (quad 3014311 3100178 3187687 3276855)))))) (n (n (n (n (n (quad 3367697 3460229 3554467 3650427) (quad 3748124 3847575 3948795 4051800)) (n (quad 4156606 4263229 4371684 4481988) (quad 4594156 4708204 4824148 4942003))) (n (n (quad 5061784 5183506 5307183 5432829) (quad 5560458 5690083 5821717 5955373)) (n (quad 6091063 6228799 6368593 6510456) (quad 6654399 6800433 6948568 7098814)))) (n (n (n (quad 7251181 7405678 7562314 7721098) (quad 7882038 8045142 8210418 8377873)) (n (quad 8547514 8719348 8893381 9069619) (quad 9248068 9428733 9611619 9796731))) (n (n (quad 9984073 10173649 10365463 10559518) (quad 10755817 10954363 11155158 11358204)) (n (quad 11563503 11771056 11980864 12192928) (quad 12407248 12623824 12842656 13063744))))) (quadraticTree 6 13287088 225600 2256))) (quadraticTree 8 32273584 369984 2256)) (quadraticTree 9 200625328 947520 2256))
theorem rank_eq_93_46 : buildWUTables 93 46 = (baseRank_93_46, tailRank_93_46) := by
  decide +kernel
private theorem baseStats_93_46 : tailBase 93 46 = (104904, 6840568, 5638496, 482956208) := by decide +kernel
private theorem plateStats_93_46 : tailPlate 93 46 = (2256, 139496) := by decide +kernel
theorem groupStats_264_93_46 : statsWU 264 93 46 = (492936, 76104280, 29631808, 13803124688) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_265_93_46 : statsWU 265 93 46 = (495192, 76702120, 29771304, 13961552288) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_266_93_46 : statsWU 266 93 46 = (497448, 77302216, 29910800, 14121177824) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_267_93_46 : statsWU 267 93 46 = (499704, 77904568, 30050296, 14282005808) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_268_93_46 : statsWU 268 93 46 = (501960, 78509176, 30189792, 14444040752) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_269_93_46 : statsWU 269 93 46 = (504216, 79116040, 30329288, 14607287168) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_270_93_46 : statsWU 270 93 46 = (506472, 79725160, 30468784, 14771749568) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_271_93_46 : statsWU 271 93 46 = (508728, 80336536, 30608280, 14937432464) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_272_93_46 : statsWU 272 93 46 = (510984, 80950168, 30747776, 15104340368) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_273_93_46 : statsWU 273 93 46 = (513240, 81566056, 30887272, 15272477792) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_274_93_46 : statsWU 274 93 46 = (515496, 82184200, 31026768, 15441849248) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_275_93_46 : statsWU 275 93 46 = (517752, 82804600, 31166264, 15612459248) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_276_93_46 : statsWU 276 93 46 = (520008, 83427256, 31305760, 15784312304) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_277_93_46 : statsWU 277 93 46 = (522264, 84052168, 31445256, 15957412928) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_278_93_46 : statsWU 278 93 46 = (524520, 84679336, 31584752, 16131765632) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_279_93_46 : statsWU 279 93 46 = (526776, 85308760, 31724248, 16307374928) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_280_93_46 : statsWU 280 93 46 = (529032, 85940440, 31863744, 16484245328) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_281_93_46 : statsWU 281 93 46 = (531288, 86574376, 32003240, 16662381344) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_282_93_46 : statsWU 282 93 46 = (533544, 87210568, 32142736, 16841787488) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_283_93_46 : statsWU 283 93 46 = (535800, 87849016, 32282232, 17022468272) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_284_93_46 : statsWU 284 93 46 = (538056, 88489720, 32421728, 17204428208) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_285_93_46 : statsWU 285 93 46 = (540312, 89132680, 32561224, 17387671808) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_286_93_46 : statsWU 286 93 46 = (542568, 89777896, 32700720, 17572203584) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_287_93_46 : statsWU 287 93 46 = (544824, 90425368, 32840216, 17758028048) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_288_93_46 : statsWU 288 93 46 = (547080, 91075096, 32979712, 17945149712) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_292_93_46 : statsWU 292 93 46 = (556104, 93696568, 33537696, 18706698608) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_297_93_46 : statsWU 297 93 46 = (567384, 97024168, 34235176, 19688363168) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_325_93_46 : statsWU 325 93 46 = (630552, 116701000, 38141064, 25821818048) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_326_93_46 : statsWU 326 93 46 = (632808, 117436456, 38280560, 26061576704) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_327_93_46 : statsWU 327 93 46 = (635064, 118174168, 38420056, 26302808528) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)

def baseRank_111_51 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3171 6392 9671) (quad 16109 22652 29301 39101)) (n (quad 49052 59160 72403 85845) (quad 99488 116251 133255 150504))) (n (n (quad 170853 191484 212400 236394) (quad 260708 285344 313033 341077)) (n (quad 369477 400902 432714 464913) (quad 500106 535715 571739 610723)))) (n (n (n (quad 650149 690015 732804 776058) (quad 819774 866373 913457 961022)) (n (quad 1011427 1062334 1113738 1167936) (quad 1222650 1277874 1335843 1394339))) (n (n (quad 1453355 1515064 1577308 1640079) (quad 1705488 1771438 1837920 1906985)) (n (quad 1976595 2046743 2119416 2192640) (quad 2266404 2342638 2419424 2496756))))) (n (n (n (n (quad 2576497 2656796 2737640 2820838) (quad 2904592 2988897 3075492 3162649)) (n (quad 3250354 3340294 3430793 3521846) (quad 3615070 3708859 3803199 3899655))) (n (n (quad 3996673 4094248 4193875 4294070) (quad 4394819 4497565 4600876 4704747)) (n (quad 4810551 4916926 5023858 5132668) (quad 5242046 5351987 5463742 5576071)))) (n (n (n (quad 5688960 5803608 5918827 6034612) (quad 6152092 6270149 6388769 6509029)) (n (quad 6629863 6751266 6874245 6997804) (quad 7121929 7247575 7373798 7500593))) (n (n (quad 7628845 7757680 7887084 8017890) (quad 8149276 8281237 8414536 8548421)) (n (quad 8682878 8818618 8954941 9091842) (quad 9229962 9368671 9507955 9648403)))))) (n (n (n (n (n (quad 9789437 9931052 10073767 10217074) (quad 10360959 10505889 10651408 10797511)) (n (quad 10944595 11092274 11240534 11389720) (quad 11539498 11689863 11841090 11992915))) (n (n (quad 12145324 12298540 12452351 12606752) (quad 12761896 12917641 13073973 13230993)) (n (quad 13388611 13546822 13705657 13865096) (quad 14025125 14185723 14346923 14508658)))) (n (n (n (quad 14670960 14833810 14997193 15161089) (quad 15325532 15490454 15655888 15821816)) (n (quad 15988222 16155087 16322446 16490230) (quad 16658473 16827158 16996268 17165786))) (n (n (quad 17335696 17505982 17676628 17847619) (quad 18018940 18190576 18362513 18534737)) (n (quad 18707234 18879991 19052995 19226233) (quad 19399693 19573363 19747231 19921286))))) (n (n (n (n (quad 20095517 20269913 20444464 20619160) (quad 20793991 20968948 21144022 21319204)) (n (quad 21494486 21669860 21845318 22020853) (quad 22196458 22372126 22547851 22723627))) (n (n (quad 22899448 23075309 23251205 23427131) (quad 23603083 23779057 23955049 24131056)) (n (quad 24307075 24483103 24659138 24835178) (quad 25011221 25187266 25363312 25539358)))) (quadraticTree 5 25715404 176046 0)))) (quadraticTree 8 31348876 176046 0)) (quadraticTree 9 76416652 176046 0))
def tailRank_111_51 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131498 141243 151517)) (n (quad 162339 173725 185695 198265) (quad 211455 225281 239764 254919))))) (n (n (n (n (quad 270768 287326 304615 322650) (quad 341454 361041 381435 402650)) (n (quad 424709 447627 471427 496123) (quad 521739 548289 575796 604275))) (n (n (quad 633749 664232 695748 728311) (quad 761944 796662 832488 869436)) (n (quad 907530 946784 987221 1028856) (quad 1071712 1115803 1161153 1207776)))) (n (n (n (quad 1255695 1304925 1355489 1407401) (quad 1460685 1515355 1571434 1628937)) (n (quad 1687887 1748298 1810194 1873589) (quad 1938506 2004960 2072974 2142562))) (n (n (quad 2213748 2286546 2360979 2437062) (quad 2514818 2594261 2675415 2758294)) (n (quad 2842921 2929311 3017487 3107463) (quad 3199263 3292901 3388400 3485775)))))) (n (n (n (n (n (quad 3585049 3686236 3789360 3894435) (quad 4001484 4110522 4221572 4334648)) (n (quad 4449774 4566964 4686241 4807620) (quad 4931124 5056767 5184573 5314556))) (n (n (quad 5446739 5581137 5717773 5856661) (quad 5997825 6141279 6287046 6435141)) (n (quad 6585587 6738398 6893598 7051201) (quad 7211230 7373700 7538633 7706044)))) (n (n (n (quad 7875955 8048381 8223343 8400857) (quad 8580943 8763617 8948899 9136805)) (n (quad 9327354 9520563 9716450 9915032) (quad 10116327 10320352 10527124 10736660))) (n (n (quad 10948976 11164088 11382012 11602763) (quad 11826356 12052806 12282127 12514333)) (n (quad 12749438 12987455 13228397 13472277) (quad 13719107 13968899 14221665 14477416))))) (n (n (n (n (quad 14736163 14997917 15262688 15530486) (quad 15801321 16075202 16352138 16632138)) (n (quad 16915210 17201362 17490602 17782937) (quad 18078374 18376920 18678581 18983363))) (n (n (quad 19291272 19602313 19916491 20233811) (quad 20554277 20877893 21204663 21534590)) (n (quad 21867677 22203927 22543342 22885924) (quad 23231675 23580596 23932688 24287952)))) (quadraticTree 5 24646388 361608 3172)))) (quadraticTree 8 37791156 463112 3172)) (quadraticTree 9 259881908 1275144 3172))
theorem rank_eq_111_51 : buildWUTables 111 51 = (baseRank_111_51, tailRank_111_51) := by
  decide +kernel
private theorem baseStats_111_51 : tailBase 111 51 = (176046, 13718900, 11261770, 1157280410) := by decide +kernel
private theorem plateStats_111_51 : tailPlate 111 51 = (3172, 233506) := by decide +kernel
theorem groupStats_295_111_51 : statsWU 295 111 51 = (762866, 132843360, 54460380, 27013156430) :=
  statsWU_of_cached (by decide) baseStats_111_51 plateStats_111_51 (by decide +kernel)

def baseRank_112_54 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3244 6541 9894) (quad 16484 23180 29983 40015)) (n (quad 50202 60545 74106 87868) (quad 101832 119000 136412 154069))) (n (n (quad 174913 196041 217454 242034) (quad 266935 292158 320525 349247)) (n (quad 378325 410521 443103 476072) (quad 512130 548602 585489 625433)))) (n (n (n (quad 665816 706639 750484 794790) (quad 839558 887310 935542 984255)) (n (quad 1035911 1088063 1140712 1196260) (quad 1252317 1308884 1368303 1428241))) (n (n (quad 1488699 1551959 1615745 1680058) (quad 1747120 1814712 1882835 1953651)) (n (quad 2024999 2096880 2171398 2246448) (quad 2322034 2400198 2478896 2558129))))) (n (n (n (n (quad 2639884 2722171 2804996 2890283) (quad 2976104 3062462 3151226 3240522)) (n (quad 3330358 3422540 3515256 3608511) (quad 3704056 3800133 3896752 3995601))) (n (n (quad 4094984 4194908 4297006 4399636) (quad 4502810 4608098 4713920 4820285)) (n (quad 4928708 5037663 5147164 5258663) (quad 5370696 5483274 5597794 5712846)))) (n (n (n (quad 5828446 5945928 6063944 6182507) (quad 6302896 6423817 6545288 6668525)) (n (quad 6792296 6916616 7042646 7169208) (quad 7296322 7425086 7554384 7684233))) (n (n (quad 7815676 7947651 8080180 8214243) (quad 8348840 8483990 8620618 8757778)) (n (quad 8895494 9034628 9174296 9314519) (quad 9456104 9598221 9740896 9884873)))))) (n (n (n (n (n (quad 10029384 10174452 10320766 10467612) (quad 10615018 10763610 10912736 11062421)) (n (quad 11213236 11364583 11516492 11669471) (quad 11822984 11977058 12132146 12287766))) (n (n (quad 12443950 12601088 12758760 12916995) (quad 13076128 13235793 13396024 13557093)) (n (quad 13718696 13880864 14043814 14207296) (quad 14371346 14536118 14701424 14867297)))) (n (n (n (quad 15033836 15200907 15368548 15536795) (quad 15705576 15874926 16044826 16215259)) (n (quad 16386205 16557701 16729674 16902160) (quad 17075141 17248599 17422516 17596875))) (n (n (quad 17771659 17946851 18122435 18298395) (quad 18474715 18651380 18828375 19005685)) (n (quad 19183296 19361194 19539365 19717796) (quad 19896474 20075386 20254520 20433864))))) (n (n (n (n (quad 20613406 20793135 20973040 21153110) (quad 21333335 21513705 21694210 21874841)) (n (quad 22055589 22236445 22417401 22598449) (quad 22779581 22960790 23142069 23323411))) (n (n (quad 23504810 23686260 23867755 24049290) (quad 24230860 24412460 24594086 24775734)) (n (quad 24957400 25139081 25320774 25502476) (quad 25684185 25865899 26047616 26229335)))) (quadraticTree 5 26411055 181720 0)))) (quadraticTree 8 32226095 181720 0)) (quadraticTree 9 78746415 181720 0))
def tailRank_112_54 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162354 173752 185737 198329) (quad 211545 225406 239929 255135))))) (n (n (n (n (quad 271041 287668 305033 323157) (quad 342057 361754 382265 403611)) (n (quad 425809 448880 472841 497713) (quad 523513 550262 577977 606679))) (n (n (quad 636385 667116 698889 731725) (quad 765641 800658 836793 874067)) (n (quad 912497 952104 992905 1034921) (quad 1078169 1122670 1168441 1215503)))) (n (n (n (quad 1263873 1313572 1364617 1417029) (quad 1470825 1526026 1582649 1640715)) (n (quad 1700241 1761248 1823753 1887777) (quad 1953337 2020454 2089145 2159431))) (n (n (quad 2231329 2304860 2380041 2456893) (quad 2535433 2615682 2697657 2781379)) (n (quad 2866865 2954136 3043209 3134105) (quad 3226841 3321438 3417913 3516287)))))) (n (n (n (n (n (quad 3616577 3718804 3822985 3929141) (quad 4037289 4147450 4259641 4373883)) (n (quad 4490193 4608592 4729097 4851729) (quad 4976505 5103446 5232569 5363895))) (n (n (quad 5497441 5633228 5771273 5911597) (quad 6054217 6199154 6346425 6496051)) (n (quad 6648049 6802440 6959241 7118473) (quad 7280153 7444302 7610937 7780079)))) (n (n (n (quad 7951745 8125956 8302729 8482085) (quad 8664041 8848618 9035833 9225706)) (n (quad 9418255 9613499 9811456 10012145) (quad 10215584 10421791 10630784 10842580))) (n (n (quad 11057196 11274649 11494955 11718130) (quad 11944190 12173150 12405025 12639830)) (n (quad 12877579 13118286 13361965 13608629) (quad 13858291 14110964 14366660 14625391))))) (n (n (n (n (quad 14887169 15152005 15419910 15690895) (quad 15964970 16242145 16522430 16805834)) (n (quad 17092366 17382035 17674849 17970816) (quad 18269944 18572240 18877711 19186364))) (n (n (quad 19498205 19813240 20131475 20452915) (quad 20777565 21105430 21436514 21770821)) (n (quad 22108355 22449119 22793116 23140349) (quad 23490820 23844531 24201484 24561680)))) (quadraticTree 5 24925120 366685 3245)))) (quadraticTree 8 38268560 470525 3245)) (quadraticTree 9 264639760 1301245 3245))
theorem rank_eq_112_54 : buildWUTables 112 54 = (baseRank_112_54, tailRank_112_54) := by
  decide +kernel
private theorem baseStats_112_54 : tailBase 112 54 = (181720, 14294225, 11771650, 1216858775) := by decide +kernel
private theorem plateStats_112_54 : tailPlate 112 54 = (3245, 241615) := by decide +kernel
theorem groupStats_302_112_54 : statsWU 302 112 54 = (801515, 142591790, 57920115, 29658631530) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_324_112_54 : statsWU 324 112 54 = (872905, 164972555, 63235645, 36677874805) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_334_112_54 : statsWU 334 112 54 = (905355, 175664830, 65651795, 40201247130) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_343_112_54 : statsWU 343 112 54 = (934560, 185565325, 67826330, 43557709635) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_346_112_54 : statsWU 346 112 54 = (944295, 188923900, 68551175, 44716424500) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_377_112_54 : statsWU 377 112 54 = (1044890, 225339290, 76041240, 57906843280) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)

end Koala7000.Anchor25QCert
