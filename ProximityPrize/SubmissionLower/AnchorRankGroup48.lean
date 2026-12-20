import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_49_27 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 649 1321 2016) (quad 3356 4739 6165 8229)) (n (quad 10353 12537 15349 18235) (quad 21195 24770 28430 32175))) (n (n (quad 36519 40956 45486 50596) (quad 55804 61110 66974 72938)) (n (quad 79002 85599 92296 99093) (quad 106398 113802 121307 129294)))) (n (n (n (quad 137380 145567 154211 162953) (quad 171797 181072 190445 199920)) (n (quad 209801 219779 229860 240321) (quad 250879 261540 272556 283668))) (n (n (quad 294884 306429 318070 329815) (quad 341864 354008 366257 378784)) (n (quad 391406 404133 417113 430187) (quad 443367 456774 470275 483882))))) (n (n (n (n (quad 497691 511593 525602 539787) (quad 554065 568450 582986 597614)) (n (quad 612350 627211 642164 657225) (quad 672386 687639 702976 718390))) (n (n (quad 733874 749421 765025 780680) (quad 796380 812120 827895 843700)) (n (quad 859531 875384 891255 907141) (quad 923039 938946 954860 970779)))) (n (n (n (quad 986701 1002625 1018550 1034475) (quad 1050400 1066325 1082250 1098175)) (n (quad 1114100 1130025 1145950 1161875) (quad 1177800 1193725 1209650 1225575))) (quadraticTree 4 1241500 15925 0)))) (quadraticTree 7 1496300 15925 0)) (quadraticTree 8 3534700 15925 0)) (quadraticTree 9 7611500 15925 0))
def tailRank_49_27 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9089 10437) (quad 11927 13568 15368 17336)))) (n (n (n (quad 19480 21809 24331 27055) (quad 29989 33142 36522 40138)) (n (quad 43998 48111 52485 57129) (quad 62051 67260 72764 78572))) (n (n (quad 84692 91133 97903 105011) (quad 112465 120274 128446 136990)) (n (quad 145914 155227 164937 175053) (quad 185583 196536 207920 219744))))) (n (n (n (n (quad 232016 244745 257939 271607) (quad 285757 300398 315538 331186)) (n (quad 347350 364039 381261 399025) (quad 417339 436211 455649 475660))) (n (n (quad 496251 517429 539200 561570) (quad 584545 608130 632330 657150)) (n (quad 682594 708666 735370 762709) (quad 790686 819304 848565 878471)))) (n (n (n (quad 909024 940225 972075 1004575) (quad 1037725 1071525 1105975 1141075)) (n (quad 1176825 1213225 1250275 1287975) (quad 1326325 1365325 1404975 1445275))) (quadraticTree 4 1486225 41600 650)))) (quadraticTree 7 2229825 52000 650)) (quadraticTree 8 14169025 135200 650)) (quadraticTree 9 69996225 301600 650))
theorem rank_eq_49_27 : buildWUTables 49 27 = (baseRank_49_27, tailRank_49_27) := by decide +kernel
private theorem baseStats_49_27 : tailBase 49 27 = (15925, 542100, 447200, 20033000) := by decide +kernel
private theorem plateStats_49_27 : tailPlate 49 27 = (650, 21125) := by decide +kernel
theorem groupStats_178_49_27 : statsWU 178 49 27 = (100425, 10132850, 3193450, 1227580250) :=
  statsWU_of_cached (by decide) baseStats_49_27 plateStats_49_27 (by decide +kernel)
theorem groupStats_179_49_27 : statsWU 179 49 27 = (101075, 10249200, 3214575, 1248406900) :=
  statsWU_of_cached (by decide) baseStats_49_27 plateStats_49_27 (by decide +kernel)

def baseRank_66_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1139 2306 3508) (quad 5838 8228 10679 14250)) (n (quad 17905 21649 26498 31456) (quad 36525 42684 48972 55392))) (n (n (quad 62883 70521 78309 87146) (quad 96145 105309 115497 125859)) (n (quad 136398 147933 159651 171555) (quad 184424 197482 210732 224914)))) (n (n (n (quad 239289 253862 269332 285000) (quad 300869 317602 334534 351673)) (n (quad 369638 387807 406183 425352) (quad 444723 464307 484643 505186))) (n (n (quad 525940 547413 569090 590984) (quad 613556 636337 659333 682974)) (n (quad 706821 730889 755561 780444) (quad 805546 831219 857100 883206))))) (n (n (n (n (quad 909842 936691 963763 991332) (quad 1019111 1047119 1075583 1104262)) (n (quad 1133168 1162497 1192038 1221812) (quad 1251968 1282341 1312945 1343898))) (n (n (quad 1375065 1406469 1438181 1470112) (quad 1502278 1534719 1567376 1600274)) (n (quad 1633406 1666759 1700351 1734144) (quad 1768156 1802375 1836793 1871398)))) (n (n (n (quad 1906209 1941187 1976351 2011690) (quad 2047195 2082855 2118690 2154660)) (n (quad 2190785 2227055 2263460 2299991) (quad 2336639 2373395 2410251 2447199))) (n (n (quad 2484231 2521340 2558519 2595761) (quad 2633060 2670410 2707805 2745240)) (n (quad 2782710 2820210 2857736 2895284) (quad 2932850 2970431 3008024 3045626)))))) (n (n (n (n (n (quad 3083235 3120849 3158466 3196085) (quad 3233705 3271325 3308945 3346565)) (n (quad 3384185 3421805 3459425 3497045) (quad 3534665 3572285 3609905 3647525))) (quadraticTree 4 3685145 37620 0)) (quadraticTree 5 4287065 37620 0)) (quadraticTree 6 5490905 37620 0))) (quadraticTree 8 7898585 37620 0)) (quadraticTree 9 17529305 37620 0))
def tailRank_66_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17390)))) (n (n (n (quad 19566 21937 24515 27309) (quad 30331 33590 37099 40866)) (n (quad 44905 49224 53837 58752) (quad 63984 69540 75436 81679))) (n (n (quad 88284 95259 102619 110371) (quad 118531 127106 136111 145554)) (n (quad 155450 165806 176638 187953) (quad 199766 212085 224925 238293))))) (n (n (n (n (quad 252205 266668 281697 297300) (quad 313492 330280 347680 365699)) (n (quad 384352 403647 423599 444215) (quad 465511 487494 510179 533574))) (n (n (quad 557694 582546 608146 634501) (quad 661626 689529 718225 747721)) (n (quad 778033 809168 841141 873960) (quad 907639 942186 977615 1013934)))) (n (n (n (quad 1051156 1089290 1128348 1168339) (quad 1209275 1251165 1294020 1337850)) (n (quad 1382665 1428475 1475290 1523119) (quad 1571971 1621855 1672779 1724751))) (n (n (quad 1777779 1831870 1887031 1943269) (quad 2000590 2059000 2118505 2179110)) (n (quad 2240820 2303640 2367574 2432626) (quad 2498800 2566099 2634526 2704084)))))) (n (n (n (n (n (quad 2774775 2846601 2919564 2993665) (quad 3068905 3145285 3222805 3301465)) (n (quad 3381265 3462205 3544285 3627505) (quad 3711865 3797365 3884005 3971785))) (quadraticTree 4 4060705 90060 1140)) (quadraticTree 5 5638465 108300 1140)) (quadraticTree 6 9669505 144780 1140))) (quadraticTree 8 21233665 217740 1140)) (quadraticTree 9 114184705 509580 1140))
theorem rank_eq_66_29 : buildWUTables 66 29 = (baseRank_66_29, tailRank_66_29) := by decide +kernel
private theorem baseStats_66_29 : tailBase 66 29 = (37620, 1732135, 1416125, 86505575) := by decide +kernel
private theorem plateStats_66_29 : tailPlate 66 29 = (1140, 49655) := by decide +kernel
theorem groupStats_175_66_29 : statsWU 175 66 29 = (163020, 16842835, 6878175, 2033779475) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_176_66_29 : statsWU 176 66 29 = (164160, 17043475, 6927830, 2069092115) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_177_66_29 : statsWU 177 66 29 = (165300, 17245255, 6977485, 2104807175) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_178_66_29 : statsWU 178 66 29 = (166440, 17448175, 7027140, 2140926935) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_184_66_29 : statsWU 184 66 29 = (173280, 18689635, 7325070, 2366271875) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_185_66_29 : statsWU 185 66 29 = (174420, 18900535, 7374725, 2405288375) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_186_66_29 : statsWU 186 66 29 = (175560, 19112575, 7424380, 2444727815) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_187_66_29 : statsWU 187 66 29 = (176700, 19325755, 7474035, 2484592475) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_188_66_29 : statsWU 188 66 29 = (177840, 19540075, 7523690, 2524884635) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_189_66_29 : statsWU 189 66 29 = (178980, 19755535, 7573345, 2565606575) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_190_66_29 : statsWU 190 66 29 = (180120, 19972135, 7623000, 2606760575) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_191_66_29 : statsWU 191 66 29 = (181260, 20189875, 7672655, 2648348915) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_192_66_29 : statsWU 192 66 29 = (182400, 20408755, 7722310, 2690373875) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_193_66_29 : statsWU 193 66 29 = (183540, 20628775, 7771965, 2732837735) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_194_66_29 : statsWU 194 66 29 = (184680, 20849935, 7821620, 2775742775) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_195_66_29 : statsWU 195 66 29 = (185820, 21072235, 7871275, 2819091275) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_196_66_29 : statsWU 196 66 29 = (186960, 21295675, 7920930, 2862885515) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)

def baseRank_67_32 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1187 2405 3656) (quad 6088 8581 11136 14864)) (n (quad 18680 22584 27650 32828) (quad 38117 44554 51124 57825))) (n (n (quad 65657 73640 81771 91013) (quad 100421 109991 120649 131485)) (n (quad 142494 154565 166823 179262) (quad 192734 206399 220250 235102)))) (n (n (n (quad 250150 265386 281589 297989) (quad 314579 332100 349820 367729)) (n (quad 386535 405539 424734 444789) (quad 465044 485489 506760 528230))) (n (n (quad 549892 572343 594995 617838) (quad 641436 665234 689225 713934)) (n (quad 738845 763948 789735 815723) (quad 841905 868734 895766 922991))))) (n (n (n (n (quad 950829 978869 1007104 1035915) (quad 1064930 1094139 1123890 1153844)) (n (quad 1183994 1214649 1245509 1276564) (quad 1308090 1339820 1371747 1404108))) (n (n (quad 1436675 1469438 1502601 1535969) (quad 1569535 1603464 1637600 1671933)) (n (quad 1706595 1741463 1776530 1811889) (quad 1847456 1883221 1919244 1955474)))) (n (n (n (quad 1991904 2028555 2065415 2102474) (quad 2139720 2177175 2214795 2252602)) (n (quad 2290585 2328733 2367036 2405484) (quad 2444067 2482776 2521602 2560536))) (n (n (quad 2599570 2638696 2677906 2717193) (quad 2756550 2795970 2835447 2874975)) (n (quad 2914548 2954161 2993809 3033487) (quad 3073191 3112917 3152661 3192420)))))) (n (n (n (n (n (quad 3232191 3271971 3311758 3351550) (quad 3391345 3431142 3470940 3510738)) (n (quad 3550536 3590334 3630132 3669930) (quad 3709728 3749526 3789324 3829122))) (quadraticTree 4 3868920 39798 0)) (quadraticTree 5 4505688 39798 0)) (quadraticTree 6 5779224 39798 0))) (quadraticTree 8 8326296 39798 0)) (quadraticTree 9 18514584 39798 0))
def tailRank_67_32 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24530 27336) (quad 30373 33654 37189 40991)) (n (quad 45070 49439 54108 59090) (quad 64395 70036 76023 82369))) (n (n (quad 89084 96181 103670 111564) (quad 119873 128610 137785 147411)) (n (quad 157498 168059 179104 190646) (quad 202695 215264 228363 242005))))) (n (n (n (n (quad 256200 270961 286298 302224) (quad 318749 335886 353645 372039)) (n (quad 391078 410775 431140 452186) (quad 473923 496364 519519 543401))) (n (n (quad 568020 593389 619518 646420) (quad 674105 702586 731873 761979)) (n (quad 792914 824691 857320 890814) (quad 925183 960440 996595 1033661)))) (n (n (n (quad 1071648 1110569 1150434 1191256) (quad 1233045 1275813 1319571 1364330)) (n (quad 1410101 1456895 1504722 1553592) (quad 1603515 1654500 1706556 1759692))) (n (n (quad 1813916 1869236 1925660 1983195) (quad 2041848 2101626 2162535 2224581)) (n (quad 2287770 2352107 2417597 2484245) (quad 2552055 2621031 2691177 2762496)))))) (n (n (n (n (n (quad 2834991 2908665 2983520 3059558) (quad 3136781 3215190 3294786 3375570)) (n (quad 3457542 3540702 3625050 3710586) (quad 3797310 3885222 3974322 4064610))) (quadraticTree 4 4156086 92664 1188)) (quadraticTree 5 5781270 111672 1188)) (quadraticTree 6 9944022 149688 1188))) (quadraticTree 8 21919062 225720 1188)) (quadraticTree 9 118479702 529848 1188))
theorem rank_eq_67_32 : buildWUTables 67 32 = (baseRank_67_32, tailRank_67_32) := by decide +kernel
private theorem baseStats_67_32 : tailBase 67 32 = (39798, 1861992, 1533620, 94435902) := by decide +kernel
private theorem plateStats_67_32 : tailPlate 67 32 = (1188, 52822) := by decide +kernel
theorem groupStats_250_67_32 : statsWU 250 67 32 = (258390, 36508824, 11252868, 6202661454) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_251_67_32 : statsWU 251 67 32 = (259578, 36807012, 11305690, 6277506642) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_252_67_32 : statsWU 252 67 32 = (260766, 37106388, 11358512, 6352949394) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_253_67_32 : statsWU 253 67 32 = (261954, 37406952, 11411334, 6428992086) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_254_67_32 : statsWU 254 67 32 = (263142, 37708704, 11464156, 6505637094) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_255_67_32 : statsWU 255 67 32 = (264330, 38011644, 11516978, 6582886794) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)

def baseRank_68_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1224 2481 3770) (quad 6279 8851 11484 15330)) (n (quad 19266 23289 28515 33855) (quad 39305 45945 52720 59625))) (n (n (quad 67704 75936 84315 93849) (quad 103551 113414 124410 135586)) (n (quad 146934 159390 172035 184860) (quad 198765 212865 227150 242484)))) (n (n (n (quad 258016 273735 290469 307401) (quad 324520 342619 360916 379400)) (n (quad 398829 418456 438270 458994) (quad 479916 501025 523009 545191))) (n (n (quad 567560 590769 614176 637770) (quad 662169 686766 711550 737104)) (n (quad 762856 788795 815469 842341) (quad 869400 897159 925116 953260))))) (n (n (n (n (quad 982069 1011076 1040270 1070094) (quad 1100116 1130325 1161129 1192131)) (n (quad 1223320 1255069 1287016 1319150) (quad 1351809 1384666 1417710 1451244))) (n (n (quad 1484976 1518895 1553269 1587841) (quad 1622600 1657779 1693156 1728720)) (n (quad 1764669 1800816 1837150 1873834) (quad 1910716 1947785 1985169 2022751)))) (n (n (n (quad 2060520 2098569 2136816 2175250) (quad 2213929 2252806 2291870 2331144)) (n (quad 2370616 2410275 2450110 2490110) (quad 2530265 2570565 2611000 2651561))) (n (n (quad 2692239 2733025 2773911 2814889) (quad 2855951 2897090 2938299 2979571)) (n (quad 3020900 3062280 3103705 3145170) (quad 3186670 3228200 3269756 3311334)))))) (n (n (n (n (n (quad 3352930 3394541 3436164 3477796) (quad 3519435 3561079 3602726 3644375)) (n (quad 3686025 3727675 3769325 3810975) (quad 3852625 3894275 3935925 3977575))) (quadraticTree 4 4019225 41650 0)) (quadraticTree 5 4685625 41650 0)) (quadraticTree 6 6018425 41650 0))) (quadraticTree 8 8684025 41650 0)) (quadraticTree 9 19346425 41650 0))
def tailRank_68_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30380 33666 37209 41020)) (n (quad 45111 49494 54180 59181) (quad 64509 70175 76191 82569))) (n (n (quad 89320 96456 103989 111930) (quad 120291 129084 138320 148011)) (n (quad 158169 168805 179931 191559) (quad 203700 216366 229569 243320))))) (n (n (n (n (quad 257631 272514 287980 304041) (quad 320709 337995 355911 374469)) (n (quad 393680 413556 434109 455350) (quad 477291 499944 523320 547431))) (n (n (quad 572289 597905 624291 651459) (quad 679420 708186 737769 768180)) (n (quad 799431 831534 864500 898341) (quad 933069 968695 1005231 1042689)))) (n (n (n (quad 1081080 1120416 1160709 1201970) (quad 1244211 1287444 1331680 1376931)) (n (quad 1423209 1470525 1518890 1568315) (quad 1618810 1670385 1723050 1776814))) (n (n (quad 1831686 1887675 1944789 2003036) (quad 2062424 2122960 2184651 2247504)) (n (quad 2311525 2376720 2443095 2510655) (quad 2579405 2649350 2720494 2792841)))))) (n (n (n (n (n (quad 2866395 2941159 3017136 3094329) (quad 3172740 3252371 3333224 3415300)) (n (quad 3498600 3583125 3668875 3755850) (quad 3844050 3933475 4024125 4116000))) (quadraticTree 4 4209100 94325 1225)) (quadraticTree 5 5865300 113925 1225)) (quadraticTree 6 10118500 153125 1225))) (quadraticTree 8 22388100 231525 1225)) (quadraticTree 9 121642500 545125 1225))
theorem rank_eq_68_35 : buildWUTables 68 35 = (baseRank_68_35, tailRank_68_35) := by decide +kernel
private theorem baseStats_68_35 : tailBase 68 35 = (41650, 1978375, 1631490, 101855075) := by decide +kernel
private theorem plateStats_68_35 : tailPlate 68 35 = (1225, 55335) := by decide +kernel
theorem groupStats_244_68_35 : statsWU 244 68 35 = (258475, 35803075, 11425785, 5944566075) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)
theorem groupStats_245_68_35 : statsWU 245 68 35 = (259700, 36103200, 11481120, 6018096700) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)
theorem groupStats_246_68_35 : statsWU 246 68 35 = (260925, 36404550, 11536455, 6092228800) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)
theorem groupStats_247_68_35 : statsWU 247 68 35 = (262150, 36707125, 11591790, 6166964825) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)
theorem groupStats_248_68_35 : statsWU 248 68 35 = (263375, 37010925, 11647125, 6242307225) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)
theorem groupStats_251_68_35 : statsWU 251 68 35 = (267050, 37929675, 11813130, 6471997175) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)
theorem groupStats_252_68_35 : statsWU 252 68 35 = (268275, 38238375, 11868465, 6549789575) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)

def baseRank_86_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1926 3891 5900) (quad 9826 13832 17919 23915)) (n (quad 30026 36255 44380 52654) (quad 61079 71385 81871 92538))) (n (n (quad 105068 117806 130752 145540) (quad 160561 175814 192885 210211)) (n (quad 227790 247160 266804 286719) (quad 308395 330361 352613 376593)))) (n (n (n (quad 400876 425457 451730 478316) (quad 505209 533755 562621 591800)) (n (quad 622590 653704 685135 718133) (quad 751459 785104 820273 855771))) (n (n (quad 891592 928890 966521 1004474) (quad 1043861 1083579 1123623 1165052)) (n (quad 1206816 1248904 1292334 1336097) (quad 1380188 1425572 1471293 1517340))))) (n (n (n (n (quad 1564637 1612269 1660231 1709394) (quad 1758896 1808726 1859714 1911039)) (n (quad 1962696 2015462 2068569 2122006) (quad 2176509 2231351 2286527 2342720))) (n (n (quad 2399256 2456124 2513966 2572149) (quad 2630668 2690112 2749901 2810024)) (n (quad 2871029 2932377 2994063 3056582) (quad 3119448 3182650 3246642 3310979)))) (n (n (n (quad 3375656 3441074 3506841 3572946) (quad 3639749 3706899 3774391 3842532)) (n (quad 3911024 3979856 4049294 4119081) (quad 4189212 4259900 4330941 4402324))) (n (n (quad 4474221 4546469 4619063 4692122) (quad 4765536 4839294 4913474 4988007)) (n (quad 5062888 5138142 5213753 5289710) (quad 5365997 5442640 5519586 5596861)))))) (n (n (n (n (n (quad 5674450 5752341 5830519 5909011) (quad 5987763 6066802 6146114 6225686)) (n (quad 6305505 6385558 6465833 6546318) (quad 6627001 6707871 6788917 6870128))) (n (n (quad 6951494 7033005 7114651 7196423) (quad 7278312 7360309 7442406 7524595)) (n (quad 7606868 7689218 7771638 7854121) (quad 7936661 8019252 8101888 8184564)))) (n (n (n (quad 8267275 8350016 8432783 8515572) (quad 8598379 8681201 8764035 8846878)) (n (quad 8929728 9012583 9095441 9178301) (quad 9261162 9344023 9426884 9509745))) (quadraticTree 4 9592606 82861 0))) (quadraticTree 6 10918382 82861 0))) (quadraticTree 8 16221486 82861 0)) (quadraticTree 9 37433902 82861 0))
def tailRank_86_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54284 59337) (quad 64732 70484 76606 83114))) (n (n (quad 90020 97341 105089 113281) (quad 121929 131051 140658 150768)) (n (quad 161393 172550 184251 196514) (quad 209350 222777 236807 251457))))) (n (n (n (n (quad 266739 282671 299264 316536) (quad 334499 353170 372561 392690)) (n (quad 413568 435213 457637 480857) (quad 504885 529739 555430 581976))) (n (n (quad 609389 637686 666879 696986) (quad 728018 759993 792923 826825)) (n (quad 861711 897599 934500 972432) (quad 1011407 1051442 1092549 1134746)))) (n (n (n (quad 1178044 1222461 1268009 1314705) (quad 1362561 1411595 1461818 1513248)) (n (quad 1565897 1619782 1674915 1731314) (quad 1788990 1847961 1908239 1969841))) (n (n (quad 2032779 2097071 2162728 2229768) (quad 2298203 2368050 2439321 2512034)) (n (quad 2586200 2661837 2738957 2817577) (quad 2897709 2979370 3062572 3147331)))))) (n (n (n (n (n (quad 3233660 3321574 3411086 3502211) (quad 3594962 3689353 3785398 3883110)) (n (quad 3982502 4083587 4186377 4290884) (quad 4397120 4505096 4614823 4726312))) (n (n (quad 4839573 4954616 5071451 5190087) (quad 5310533 5432798 5556890 5682817)) (n (quad 5810587 5940207 6071684 6205025) (quad 6340236 6477323 6616292 6757148)))) (n (n (n (quad 6899896 7044541 7191087 7339538) (quad 7489898 7642170 7796357 7952462)) (n (quad 8110487 8270434 8432305 8596101) (quad 8761823 8929472 9099048 9270551))) (quadraticTree 4 9443981 175357 1927))) (quadraticTree 6 12480933 206189 1927))) (quadraticTree 8 29561861 329517 1927)) (quadraticTree 9 176815493 822829 1927))
theorem rank_eq_86_40 : buildWUTables 86 40 = (baseRank_86_40, tailRank_86_40) := by decide +kernel
private theorem baseStats_86_40 : tailBase 86 40 = (82861, 4990930, 4102255, 325624460) := by decide +kernel
private theorem plateStats_86_40 : tailPlate 86 40 = (1927, 109921) := by decide +kernel
theorem groupStats_254_86_40 : statsWU 254 86 40 = (408524, 60353640, 22678904, 10512363100) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_264_86_40 : statsWU 264 86 40 = (427794, 65354205, 23778114, 11810168695) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_265_86_40 : statsWU 265 86 40 = (429721, 65864860, 23888035, 11945492270) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_266_86_40 : statsWU 266 86 40 = (431648, 66377442, 23997956, 12081839082) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_267_86_40 : statsWU 267 86 40 = (433575, 66891951, 24107877, 12219212985) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_268_86_40 : statsWU 268 86 40 = (435502, 67408387, 24217798, 12357617833) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_269_86_40 : statsWU 269 86 40 = (437429, 67926750, 24327719, 12497057480) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_270_86_40 : statsWU 270 86 40 = (439356, 68447040, 24437640, 12637535780) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_271_86_40 : statsWU 271 86 40 = (441283, 68969257, 24547561, 12779056587) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_272_86_40 : statsWU 272 86 40 = (443210, 69493401, 24657482, 12921623755) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_273_86_40 : statsWU 273 86 40 = (445137, 70019472, 24767403, 13065241138) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_274_86_40 : statsWU 274 86 40 = (447064, 70547470, 24877324, 13209912590) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_275_86_40 : statsWU 275 86 40 = (448991, 71077395, 24987245, 13355641965) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_276_86_40 : statsWU 276 86 40 = (450918, 71609247, 25097166, 13502433117) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_279_86_40 : statsWU 279 86 40 = (456699, 73216365, 25426929, 13949215775) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_280_86_40 : statsWU 280 86 40 = (458626, 73755925, 25536850, 14100292575) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_281_86_40 : statsWU 281 86 40 = (460553, 74297412, 25646771, 14252450422) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_282_86_40 : statsWU 282 86 40 = (462480, 74840826, 25756692, 14405693170) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_285_86_40 : statsWU 285 86 40 = (468261, 76482630, 26086455, 14871969360) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_288_86_40 : statsWU 288 86 40 = (474042, 78141777, 26416218, 15348148403) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_289_86_40 : statsWU 289 86 40 = (475969, 78698680, 26526139, 15509093370) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_290_86_40 : statsWU 290 86 40 = (477896, 79257510, 26636060, 15671154070) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_291_86_40 : statsWU 291 86 40 = (479823, 79818267, 26745981, 15834334357) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_292_86_40 : statsWU 292 86 40 = (481750, 80380951, 26855902, 15998638085) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_293_86_40 : statsWU 293 86 40 = (483677, 80945562, 26965823, 16164069108) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_294_86_40 : statsWU 294 86 40 = (485604, 81512100, 27075744, 16330631280) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_295_86_40 : statsWU 295 86 40 = (487531, 82080565, 27185665, 16498328455) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_296_86_40 : statsWU 296 86 40 = (489458, 82650957, 27295586, 16667164487) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_297_86_40 : statsWU 297 86 40 = (491385, 83223276, 27405507, 16837143230) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_298_86_40 : statsWU 298 86 40 = (493312, 83797522, 27515428, 17008268538) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)

def baseRank_87_43 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1979 4000 6063) (quad 10101 14220 18420 24588)) (n (quad 30873 37275 45635 54145) (quad 62805 73410 84195 95160))) (n (n (quad 108054 121155 134463 149681) (quad 165130 180810 198378 216198)) (n (quad 234270 254205 274410 294885) (quad 317195 339790 362670 387354)))) (n (n (n (quad 412335 437613 464661 492015) (quad 519675 549068 578773 608790)) (n (quad 640500 672525 704865 738855) (quad 773160 807781 844007 880548))) (n (n (quad 917405 955823 994555 1033604) (quad 1074169 1115048 1156244 1198912)) (n (quad 1241893 1285192 1329918 1374957) (quad 1420314 1467054 1514106 1561477))))) (n (n (n (n (quad 1610186 1659207 1708547 1759181) (quad 1810126 1861391 1913905 1966730)) (n (quad 2019875 2074225 2128885 2183866) (quad 2240007 2296458 2353230 2411118))) (n (n (quad 2469315 2527834 2587424 2647323) (quad 2707544 2768792 2830348 2892227)) (n (quad 2955088 3018257 3081749 3146179) (quad 3210916 3275977 3341931 3408192)))) (n (n (n (quad 3474777 3542211 3609951 3678016) (quad 3746885 3816060 3885560 3955820)) (n (quad 4026385 4097276 4168882 4240793) (quad 4313030 4385938 4459150 4532689))) (n (n (quad 4606854 4681323 4756119 4831497) (quad 4907178 4983187 5059733 5136582)) (n (quad 5213759 5291429 5369401 5447702) (quad 5526451 5605502 5684882 5764666)))))) (n (n (n (n (n (quad 5844751 5925166 6005940 6087015) (quad 6168420 6250140 6332161 6414469)) (n (quad 6497050 6579891 6662979 6746301) (quad 6829845 6913599 6997551 7081690))) (n (n (quad 7166005 7250485 7335120 7419900) (quad 7504815 7589856 7675014 7760280)) (n (quad 7845646 7931104 8016646 8102265) (quad 8187954 8273706 8359515 8445375)))) (n (n (n (quad 8531280 8617225 8703205 8789215) (quad 8875251 8961309 9047385 9133476)) (n (quad 9219579 9305691 9391810 9477934) (quad 9564061 9650190 9736320 9822450))) (quadraticTree 4 9908580 86130 0))) (quadraticTree 6 11286660 86130 0))) (quadraticTree 8 16798980 86130 0)) (quadraticTree 9 38848260 86130 0))
def tailRank_87_43 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70499 76633 83156))) (n (n (quad 90083 97429 105209 113437) (quad 122129 131299 140962 151133)) (n (quad 161827 173058 184842 197193) (quad 210126 223656 237798 252566))))) (n (n (n (n (quad 267976 284042 300779 318202) (quad 336326 355165 374735 395050)) (n (quad 416125 437975 460615 484059) (quad 508323 533421 559368 586179))) (n (n (quad 613869 642452 671944 702359) (quad 733712 766018 799292 833548)) (n (quad 868802 905068 942361 980696) (quad 1020088 1060551 1102101 1144752)))) (n (n (n (quad 1188519 1233417 1279461 1326665) (quad 1375045 1424615 1475390 1527385)) (n (quad 1580615 1635094 1690838 1747861) (quad 1806178 1865804 1926754 1989042))) (n (n (quad 2052684 2117694 2184087 2251878) (quad 2321082 2391713 2463787 2537318)) (n (quad 2612321 2688811 2766803 2846311) (quad 2927351 3009937 3094084 3179807)))))) (n (n (n (n (n (quad 3267121 3356040 3446580 3538755) (quad 3632580 3728070 3825239 3924101)) (n (quad 4024670 4126959 4230981 4336749) (quad 4444275 4553571 4664649 4777520))) (n (n (quad 4892195 5008685 5127000 5247150) (quad 5369145 5492994 5618706 5746290)) (n (quad 5875754 6007106 6140354 6275505) (quad 6412566 6551544 6692445 6835275)))) (n (n (n (quad 6980040 7126745 7275395 7425995) (quad 7578549 7733061 7889535 8047974)) (n (quad 8208381 8370759 8535110 8701436) (quad 8869739 9040020 9212280 9386520))) (quadraticTree 4 9562740 178200 1980))) (quadraticTree 6 12651540 209880 1980))) (quadraticTree 8 30075540 336600 1980)) (quadraticTree 9 180872340 843480 1980))
theorem rank_eq_87_43 : buildWUTables 87 43 = (baseRank_87_43, tailRank_87_43) := by decide +kernel
private theorem baseStats_87_43 : tailBase 87 43 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_43 : tailPlate 87 43 = (1980, 114510) := by decide +kernel
theorem groupStats_262_87_43 : statsWU 262 87 43 = (434610, 66060060, 24481710, 11857407870) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_263_87_43 : statsWU 263 87 43 = (436590, 66580800, 24596220, 11994362490) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_264_87_43 : statsWU 264 87 43 = (438570, 67103520, 24710730, 12132360570) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_265_87_43 : statsWU 265 87 43 = (440550, 67628220, 24825240, 12271406070) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_266_87_43 : statsWU 266 87 43 = (442530, 68154900, 24939750, 12411502950) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_267_87_43 : statsWU 267 87 43 = (444510, 68683560, 25054260, 12552655170) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_268_87_43 : statsWU 268 87 43 = (446490, 69214200, 25168770, 12694866690) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_269_87_43 : statsWU 269 87 43 = (448470, 69746820, 25283280, 12838141470) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_270_87_43 : statsWU 270 87 43 = (450450, 70281420, 25397790, 12982483470) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_271_87_43 : statsWU 271 87 43 = (452430, 70818000, 25512300, 13127896650) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_272_87_43 : statsWU 272 87 43 = (454410, 71356560, 25626810, 13274384970) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_273_87_43 : statsWU 273 87 43 = (456390, 71897100, 25741320, 13421952390) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_274_87_43 : statsWU 274 87 43 = (458370, 72439620, 25855830, 13570602870) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_275_87_43 : statsWU 275 87 43 = (460350, 72984120, 25970340, 13720340370) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_276_87_43 : statsWU 276 87 43 = (462330, 73530600, 26084850, 13871168850) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_277_87_43 : statsWU 277 87 43 = (464310, 74079060, 26199360, 14023092270) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_278_87_43 : statsWU 278 87 43 = (466290, 74629500, 26313870, 14176114590) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_279_87_43 : statsWU 279 87 43 = (468270, 75181920, 26428380, 14330239770) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_280_87_43 : statsWU 280 87 43 = (470250, 75736320, 26542890, 14485471770) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_281_87_43 : statsWU 281 87 43 = (472230, 76292700, 26657400, 14641814550) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_282_87_43 : statsWU 282 87 43 = (474210, 76851060, 26771910, 14799272070) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_283_87_43 : statsWU 283 87 43 = (476190, 77411400, 26886420, 14957848290) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_284_87_43 : statsWU 284 87 43 = (478170, 77973720, 27000930, 15117547170) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_285_87_43 : statsWU 285 87 43 = (480150, 78538020, 27115440, 15278372670) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_286_87_43 : statsWU 286 87 43 = (482130, 79104300, 27229950, 15440328750) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_287_87_43 : statsWU 287 87 43 = (484110, 79672560, 27344460, 15603419370) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_288_87_43 : statsWU 288 87 43 = (486090, 80242800, 27458970, 15767648490) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_289_87_43 : statsWU 289 87 43 = (488070, 80815020, 27573480, 15933020070) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_290_87_43 : statsWU 290 87 43 = (490050, 81389220, 27687990, 16099538070) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_291_87_43 : statsWU 291 87 43 = (492030, 81965400, 27802500, 16267206450) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_292_87_43 : statsWU 292 87 43 = (494010, 82543560, 27917010, 16436029170) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_293_87_43 : statsWU 293 87 43 = (495990, 83123700, 28031520, 16606010190) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_294_87_43 : statsWU 294 87 43 = (497970, 83705820, 28146030, 16777153470) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_295_87_43 : statsWU 295 87 43 = (499950, 84289920, 28260540, 16949462970) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_296_87_43 : statsWU 296 87 43 = (501930, 84876000, 28375050, 17122942650) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)

def baseRank_88_46 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2024 4091 6200) (quad 10329 14541 18834 25140)) (n (quad 31566 38109 46655 55355) (quad 64205 75045 86070 97275))) (n (n (quad 110454 123846 137445 152999) (quad 168791 184814 202770 220986)) (n (quad 239454 259830 280485 301410) (quad 324215 347315 370700 395934)))) (n (n (n (quad 421476 447315 474969 502941) (quad 531219 561275 591656 622349)) (n (quad 654780 687540 720615 755385) (quad 790485 825900 862965 900360))) (n (n (quad 938070 977385 1017030 1056990) (quad 1098510 1140360 1182525 1226205)) (n (quad 1270215 1314540 1360335 1406460) (quad 1452900 1500765 1548960 1597470))))) (n (n (n (n (quad 1647360 1697580 1748115 1799985) (quad 1852185 1904700 1958505 2012640)) (n (quad 2067090 2122785 2178810 2235150) (quad 2292690 2350560 2408745 2468085))) (n (n (quad 2527755 2587740 2648835 2710260) (quad 2772000 2834805 2897940 2961390)) (n (quad 3025860 3090660 3155775 3221865) (quad 3288285 3355020 3422685 3490680)))) (n (n (n (quad 3558990 3628185 3697710 3767550) (quad 3838230 3909240 3980565 4052685)) (n (quad 4125135 4197900 4271415 4345260) (quad 4419420 4494285 4569480 4644990))) (n (n (quad 4721160 4797660 4874475 4951905) (quad 5029665 5107740 5186385 5265360)) (n (quad 5344650 5424465 5504610 5585070) (quad 5666010 5747280 5828865 5910885)))))) (n (n (n (n (n (quad 5993235 6075900 6158955 6242340) (quad 6326040 6410085 6494460 6579150)) (n (quad 6664141 6749419 6834970 6920781) (quad 7006839 7093131 7179645 7266369))) (n (n (quad 7353291 7440400 7527685 7615135) (quad 7702740 7790490 7878375 7966386)) (n (quad 8054514 8142750 8231086 8319514) (quad 8408026 8496615 8585274 8673996)))) (n (n (n (quad 8762775 8851605 8940480 9029395) (quad 9118345 9207325 9296331 9385359)) (n (quad 9474405 9563466 9652539 9741621) (quad 9830710 9919804 10008901 10098000))) (quadraticTree 4 10187100 89100 0))) (quadraticTree 6 11612700 89100 0))) (quadraticTree 8 17315100 89100 0)) (quadraticTree 9 40124700 89100 0))
def tailRank_88_46 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76635 83160))) (n (n (quad 90090 97440 105225 113460) (quad 122160 131340 141015 151200)) (n (quad 161910 173160 184965 197340) (quad 210300 223860 238035 252840))))) (n (n (n (n (quad 268290 284400 301185 318660) (quad 336840 355740 375375 395760)) (n (quad 416910 438840 461565 485100) (quad 509460 534660 560715 587640))) (n (n (quad 615450 644160 673785 704340) (quad 735840 768300 801735 836160)) (n (quad 871590 908040 945525 984060) (quad 1023660 1064340 1106115 1149000)))) (n (n (n (quad 1193010 1238160 1284465 1331940) (quad 1380600 1430460 1481535 1533840)) (n (quad 1587390 1642200 1698285 1755660) (quad 1814340 1874340 1935675 1998360))) (n (n (quad 2062410 2127840 2194665 2262900) (quad 2332560 2403660 2476215 2550240)) (n (quad 2625750 2702760 2781285 2861340) (quad 2942940 3026100 3110835 3197160)))))) (n (n (n (n (n (quad 3285090 3374640 3465825 3558660) (quad 3653160 3749340 3847215 3946800)) (n (quad 4048109 4151156 4255955 4362519) (quad 4470861 4580994 4692930 4806681))) (n (n (quad 4922259 5039675 5158940 5280065) (quad 5403060 5527935 5654700 5783364)) (n (quad 5913936 6046425 6180839 6317186) (quad 6455474 6595710 6737901 6882054)))) (n (n (n (quad 7028175 7176270 7326345 7478405) (quad 7632455 7788500 7946544 8106591)) (n (quad 8268645 8432709 8598786 8766879) (quad 8936990 9109121 9283274 9459450))) (quadraticTree 4 9637650 180225 2025))) (quadraticTree 6 12764250 212625 2025))) (quadraticTree 8 30454650 342225 2025)) (quadraticTree 9 184160250 860625 2025))
theorem rank_eq_88_46 : buildWUTables 88 46 = (baseRank_88_46, tailRank_88_46) := by decide +kernel
private theorem baseStats_88_46 : tailBase 88 46 = (89100, 5494500, 4529580, 366913800) := by decide +kernel
private theorem plateStats_88_46 : tailPlate 88 46 = (2025, 118470) := by decide +kernel
theorem groupStats_259_88_46 : statsWU 259 88 46 = (437400, 65924550, 24906420, 11710174050) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_260_88_46 : statsWU 260 88 46 = (439425, 66451050, 25024890, 11847064050) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_261_88_46 : statsWU 261 88 46 = (441450, 66979575, 25143360, 11985009075) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_262_88_46 : statsWU 262 88 46 = (443475, 67510125, 25261830, 12124013175) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_263_88_46 : statsWU 263 88 46 = (445500, 68042700, 25380300, 12264080400) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_264_88_46 : statsWU 264 88 46 = (447525, 68577300, 25498770, 12405214800) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_265_88_46 : statsWU 265 88 46 = (449550, 69113925, 25617240, 12547420425) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_266_88_46 : statsWU 266 88 46 = (451575, 69652575, 25735710, 12690701325) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_275_88_46 : statsWU 275 88 46 = (469800, 74591550, 26801940, 14029285050) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_276_88_46 : statsWU 276 88 46 = (471825, 75150450, 26920410, 14183541450) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_277_88_46 : statsWU 277 88 46 = (473850, 75711375, 27038880, 14338917675) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_280_88_46 : statsWU 280 88 46 = (479925, 77406300, 27394290, 14811805800) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_283_88_46 : statsWU 283 88 46 = (486000, 79119450, 27749700, 15294918150) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_284_88_46 : statsWU 284 88 46 = (488025, 79694550, 27868170, 15458246550) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_287_88_46 : statsWU 287 88 46 = (494100, 81432000, 28223580, 15955161300) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_288_88_46 : statsWU 288 88 46 = (496125, 82015200, 28342050, 16123122900) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_289_88_46 : statsWU 289 88 46 = (498150, 82600425, 28460520, 16292252925) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_290_88_46 : statsWU 290 88 46 = (500175, 83187675, 28578990, 16462555425) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_291_88_46 : statsWU 291 88 46 = (502200, 83776950, 28697460, 16634034450) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_292_88_46 : statsWU 292 88 46 = (504225, 84368250, 28815930, 16806694050) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_293_88_46 : statsWU 293 88 46 = (506250, 84961575, 28934400, 16980538275) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_294_88_46 : statsWU 294 88 46 = (508275, 85556925, 29052870, 17155571175) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)

end Koala7000.Anchor25QCert
