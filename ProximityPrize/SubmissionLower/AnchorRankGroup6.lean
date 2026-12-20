import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_64_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1084 2197 3342) (quad 5564 7844 10183 13591)) (n (quad 17082 20657 25290 30028) (quad 34872 40760 46772 52909))) (n (n (quad 60073 67377 74822 83274) (quad 91879 100638 110381 120287)) (n (quad 130357 141385 152583 163952) (quad 176250 188722 201369 214913)))) (n (n (n (quad 228633 242530 257292 272230) (quad 287348 303296 319422 335727)) (n (quad 352830 370109 387570 405793) (quad 424194 442776 462088 481576))) (n (n (quad 501248 521614 542158 562885) (quad 584274 605839 627590 649967)) (n (quad 672522 695262 718596 742106) (quad 765804 790060 814494 839115))))) (n (n (n (n (quad 864262 889585 915098 941101) (quad 967282 993652 1020480 1047484)) (n (quad 1074680 1102298 1130094 1158081) (quad 1186458 1215011 1243758 1272859))) (n (n (quad 1302138 1331610 1361404 1391374) (quad 1421540 1451992 1482622 1513447)) (n (quad 1544526 1575781 1607234 1638905) (quad 1670754 1702800 1735032 1767441)))) (n (n (n (quad 1800015 1832775 1865680 1898750) (quad 1931975 1965345 1998850 2032481)) (n (quad 2066229 2100085 2134041 2168089) (quad 2202221 2236430 2270709 2305051))) (n (n (quad 2339450 2373900 2408395 2442930) (quad 2477500 2512100 2546726 2581374)) (n (quad 2616040 2650721 2685414 2720116) (quad 2754825 2789539 2824256 2858975)))))) (quadraticTree 7 2893695 34720 0)) (quadraticTree 8 7337855 34720 0)) (quadraticTree 9 16226175 34720 0))
def tailRank_64_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19568 21942 24523 27323) (quad 30351 33620 37139 40921)) (n (quad 44975 49314 53947 58887) (quad 64143 69728 75651 81925))) (n (n (quad 88559 95566 102955 110739) (quad 118927 127532 136563 146033)) (n (quad 155951 166330 177179 188511) (quad 200335 212664 225507 238877))))) (n (n (n (n (quad 252783 267238 282251 297835) (quad 313999 330756 348115 366089)) (n (quad 384687 403922 423803 444343) (quad 465551 487440 510019 533301))) (n (n (quad 557295 582014 607467 633667) (quad 660623 688348 716851 746145)) (n (quad 776239 807146 838875 871439) (quad 904847 939112 974243 1010252)))) (n (n (n (quad 1047149 1084945 1123650 1163275) (quad 1203830 1245325 1287770 1331174)) (n (quad 1375546 1420895 1467229 1514556) (quad 1562884 1612220 1662571 1713944))) (n (n (quad 1766345 1819780 1874255 1929775) (quad 1986345 2043970 2102654 2162401)) (n (quad 2223215 2285099 2348056 2412089) (quad 2477200 2543391 2610664 2679020)))))) (quadraticTree 7 2748460 70525 1085)) (quadraticTree 8 20594540 209405 1085)) (quadraticTree 9 109616620 487165 1085))
theorem rank_eq_64_30 : buildWUTables 64 30 = (baseRank_64_30, tailRank_64_30) := by decide +kernel
private theorem baseStats_64_30 : tailBase 64 30 = (34720, 1550465, 1275650, 75076575) := by decide +kernel
private theorem plateStats_64_30 : tailPlate 64 30 = (1085, 46035) := by decide +kernel
theorem groupStats_148_64_30 : statsWU 148 64 30 = (126945, 11326315, 5188625, 1166836125) :=
  statsWU_of_cached (by decide) baseStats_64_30 plateStats_64_30 (by decide +kernel)
theorem groupStats_172_64_30 : statsWU 172 64 30 = (152985, 15505735, 6293465, 1838880785) :=
  statsWU_of_cached (by decide) baseStats_64_30 plateStats_64_30 (by decide +kernel)
theorem groupStats_181_64_30 : statsWU 181 64 30 = (162750, 17234140, 6707780, 2144873570) :=
  statsWU_of_cached (by decide) baseStats_64_30 plateStats_64_30 (by decide +kernel)
theorem groupStats_183_64_30 : statsWU 183 64 30 = (164920, 17630165, 6799850, 2217148675) :=
  statsWU_of_cached (by decide) baseStats_64_30 plateStats_64_30 (by decide +kernel)
theorem groupStats_185_64_30 : statsWU 185 64 30 = (167090, 18030530, 6891920, 2291016560) :=
  statsWU_of_cached (by decide) baseStats_64_30 plateStats_64_30 (by decide +kernel)
theorem groupStats_186_64_30 : statsWU 186 64 30 = (168175, 18232340, 6937955, 2328553220) :=
  statsWU_of_cached (by decide) baseStats_64_30 plateStats_64_30 (by decide +kernel)
theorem groupStats_187_64_30 : statsWU 187 64 30 = (169260, 18435235, 6983990, 2366494585) :=
  statsWU_of_cached (by decide) baseStats_64_30 plateStats_64_30 (by decide +kernel)
theorem groupStats_189_64_30 : statsWU 189 64 30 = (171430, 18844280, 7076060, 2443600110) :=
  statsWU_of_cached (by decide) baseStats_64_30 plateStats_64_30 (by decide +kernel)
theorem groupStats_190_64_30 : statsWU 190 64 30 = (172515, 19050430, 7122095, 2482768610) :=
  statsWU_of_cached (by decide) baseStats_64_30 plateStats_64_30 (by decide +kernel)
theorem groupStats_191_64_30 : statsWU 191 64 30 = (173600, 19257665, 7168130, 2522350495) :=
  statsWU_of_cached (by decide) baseStats_64_30 plateStats_64_30 (by decide +kernel)
theorem groupStats_206_64_30 : statsWU 206 64 30 = (189875, 22496390, 7858655, 3167160570) :=
  statsWU_of_cached (by decide) baseStats_64_30 plateStats_64_30 (by decide +kernel)
theorem groupStats_207_64_30 : statsWU 207 64 30 = (190960, 22720985, 7904690, 3213651735) :=
  statsWU_of_cached (by decide) baseStats_64_30 plateStats_64_30 (by decide +kernel)
theorem groupStats_223_64_30 : statsWU 223 64 30 = (208320, 26462065, 8641250, 4020223375) :=
  statsWU_of_cached (by decide) baseStats_64_30 plateStats_64_30 (by decide +kernel)
theorem groupStats_225_64_30 : statsWU 225 64 30 = (210490, 26949230, 8733320, 4129592460) :=
  statsWU_of_cached (by decide) baseStats_64_30 plateStats_64_30 (by decide +kernel)
theorem groupStats_226_64_30 : statsWU 226 64 30 = (211575, 27194440, 8779355, 4185009920) :=
  statsWU_of_cached (by decide) baseStats_64_30 plateStats_64_30 (by decide +kernel)
theorem groupStats_227_64_30 : statsWU 227 64 30 = (212660, 27440735, 8825390, 4240918885) :=
  statsWU_of_cached (by decide) baseStats_64_30 plateStats_64_30 (by decide +kernel)
theorem groupStats_228_64_30 : statsWU 228 64 30 = (213745, 27688115, 8871425, 4297321525) :=
  statsWU_of_cached (by decide) baseStats_64_30 plateStats_64_30 (by decide +kernel)
theorem groupStats_229_64_30 : statsWU 229 64 30 = (214830, 27936580, 8917460, 4354220010) :=
  statsWU_of_cached (by decide) baseStats_64_30 plateStats_64_30 (by decide +kernel)

def baseRank_65_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1121 2273 3456) (quad 5756 8115 10533 14061)) (n (quad 17673 21369 26165 31067) (quad 36075 42170 48390 54735))) (n (n (quad 62151 69708 77406 86156) (quad 95060 104118 114206 124458)) (n (quad 134874 146295 157887 169650) (quad 182390 195305 208395 222431)))) (n (n (n (quad 236643 251031 266332 281808) (quad 297461 313993 330700 347584)) (n (quad 365314 383218 401300 420194) (quad 439262 458508 478533 498731))) (n (n (quad 519108 540230 561525 582999) (quad 605185 627543 650081 673297)) (n (quad 696685 720253 744466 768850) (quad 793415 818591 843938 869466))))) (n (n (n (n (quad 895572 921848 948306 975308) (quad 1002480 1029834 1057699 1085733)) (n (quad 1113950 1142644 1171507 1200553) (quad 1230043 1259701 1289543 1319795))) (n (n (quad 1350215 1380819 1411800 1442948) (quad 1474281 1505957 1537800 1569828)) (n (quad 1602166 1634670 1667360 1700326) (quad 1733458 1766776 1800337 1834063)))) (n (n (n (quad 1867976 1902098 1936385 1970859) (quad 2005509 2040324 2075294 2110409)) (n (quad 2145659 2181035 2216528 2252129) (quad 2287830 2323623 2359500 2395454))) (n (n (quad 2431478 2467565 2503709 2539904) (quad 2576144 2612424 2648739 2685084)) (n (quad 2721455 2757848 2794259 2830685) (quad 2867123 2903570 2940024 2976483)))))) (n (n (n (n (n (quad 3012945 3049409 3085874 3122339) (quad 3158804 3195269 3231734 3268199)) (n (quad 3304664 3341129 3377594 3414059) (quad 3450524 3486989 3523454 3559919))) (quadraticTree 4 3596384 36465 0)) (quadraticTree 5 4179824 36465 0)) (quadraticTree 6 5346704 36465 0))) (quadraticTree 8 7680464 36465 0)) (quadraticTree 9 17015504 36465 0))
def tailRank_65_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24530 27336) (quad 30373 33653 37187 40986)) (n (quad 45061 49424 54085 59056) (quad 64348 69972 75939 82261))) (n (n (quad 88948 96012 103464 111315) (quad 119576 128259 137374 146933)) (n (quad 156947 167427 178384 189830) (quad 201775 214231 227209 240720))))) (n (n (n (n (quad 254775 269386 284563 300318) (quad 316662 333606 351161 369339)) (n (quad 388150 407606 427718 448497) (quad 469954 492101 514948 538507))) (n (n (quad 562789 587805 613566 640084) (quad 667369 695433 724287 753942)) (n (quad 784409 815700 847825 880796) (quad 914624 949320 984895 1021361)))) (n (n (n (quad 1058728 1097008 1136212 1176351) (quad 1217436 1259478 1302487 1346473)) (n (quad 1391446 1437415 1484389 1532377) (quad 1581387 1631427 1682505 1734628))) (n (n (quad 1787803 1842037 1897336 1953706) (quad 2011153 2069682 2129298 2190006)) (n (quad 2251810 2314714 2378722 2443837) (quad 2510062 2577400 2645853 2715423)))))) (n (n (n (n (n (quad 2786112 2857921 2930851 3004903) (quad 3080077 3156373 3233791 3312331)) (n (quad 3391993 3472777 3554683 3637711) (quad 3721861 3807133 3893527 3981043))) (quadraticTree 4 4069681 89760 1122)) (quadraticTree 5 5640481 107712 1122)) (quadraticTree 6 9643777 143616 1122))) (quadraticTree 8 21097153 215424 1122)) (quadraticTree 9 112867777 502656 1122))
theorem rank_eq_65_33 : buildWUTables 65 33 = (baseRank_65_33, tailRank_65_33) := by decide +kernel
private theorem baseStats_65_33 : tailBase 65 33 = (36465, 1654576, 1364352, 81388384) := by decide +kernel
private theorem plateStats_65_33 : tailPlate 65 33 = (1122, 48433) := by decide +kernel
theorem groupStats_249_65_33 : statsWU 249 65 33 = (244035, 34243066, 10324457, 5789770954) :=
  statsWU_of_cached (by decide) baseStats_65_33 plateStats_65_33 (by decide +kernel)
theorem groupStats_250_65_33 : statsWU 250 65 33 = (245157, 34523566, 10372890, 5859895954) :=
  statsWU_of_cached (by decide) baseStats_65_33 plateStats_65_33 (by decide +kernel)
theorem groupStats_251_65_33 : statsWU 251 65 33 = (246279, 34805188, 10421323, 5930583076) :=
  statsWU_of_cached (by decide) baseStats_65_33 plateStats_65_33 (by decide +kernel)

def baseRank_66_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1155 2342 3560) (quad 5929 8359 10848 14481)) (n (quad 18201 22005 26943 31991) (quad 37145 43420 49825 56355))) (n (n (quad 63990 71772 79695 88704) (quad 97874 107198 117586 128146)) (n (quad 138870 150633 162576 174690) (quad 187815 201125 214610 229075)))) (n (n (n (quad 243727 258555 274329 290290) (quad 306427 323476 340712 358124)) (n (quad 376414 394891 413544 433041) (quad 452725 472585 493255 514112))) (n (n (quad 535145 556954 578950 601122) (quad 624036 647137 670414 694399)) (n (quad 718571 742919 767941 793150) (quad 818535 844560 870772 897160))))) (n (n (n (n (quad 924154 951335 978692 1006621) (quad 1034737 1063029 1091859 1120876)) (n (quad 1150069 1179766 1209650 1239710) (quad 1270240 1300957 1331850 1363179))) (n (n (quad 1394695 1426387 1458481 1490762) (quad 1523219 1556044 1589056 1622244)) (n (quad 1655766 1689475 1723360 1757545) (quad 1791917 1826465 1861279 1896280)))) (n (n (n (quad 1931457 1966866 2002462 2038234) (quad 2074204 2110361 2146694 2183192)) (n (quad 2219845 2256643 2293576 2330635) (quad 2367811 2405095 2442479 2479955))) (n (n (quad 2517515 2555152 2592859 2630629) (quad 2668456 2706334 2744257 2782220)) (n (quad 2820218 2858246 2896300 2934376) (quad 2972470 3010579 3048700 3086830)))))) (n (n (n (n (n (quad 3124967 3163109 3201254 3239401) (quad 3277549 3315697 3353845 3391993)) (n (quad 3430141 3468289 3506437 3544585) (quad 3582733 3620881 3659029 3697177))) (quadraticTree 4 3735325 38148 0)) (quadraticTree 5 4345693 38148 0)) (quadraticTree 6 5566429 38148 0))) (quadraticTree 8 8007901 38148 0)) (quadraticTree 9 17773789 38148 0))
def tailRank_66_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27338) (quad 30377 33660 37198 41002)) (n (quad 45084 49455 54126 59109) (quad 64415 70055 76041 82384))) (n (n (quad 89095 96186 103668 111552) (quad 119850 128573 137732 147339)) (n (quad 157405 167941 178959 190470) (quad 202485 215016 228074 241670))))) (n (n (n (n (quad 255816 270523 285802 301665) (quad 318123 335187 352869 371180)) (n (quad 390131 409734 430000 450940) (quad 472566 494889 517920 541671))) (n (n (quad 566153 591377 617355 644098) (quad 671617 699924 729030 758946)) (n (quad 789684 821255 853670 886941) (quad 921079 956095 992001 1028808)))) (n (n (n (quad 1066527 1105170 1144748 1185272) (quad 1226754 1269205 1312636 1357058)) (n (quad 1402481 1448915 1496370 1544855) (quad 1594379 1644951 1696579 1749271))) (n (n (quad 1803035 1857878 1913807 1970829) (quad 2028950 2088176 2148513 2209966)) (n (quad 2272540 2336240 2401070 2467034) (quad 2534136 2602379 2671766 2742300)))))) (n (n (n (n (n (quad 2813983 2886817 2960804 3035945) (quad 3112241 3189693 3268301 3348065)) (n (quad 3428985 3511061 3594293 3678681) (quad 3764225 3850925 3938781 4027793))) (quadraticTree 4 4117961 91324 1156)) (quadraticTree 5 5717865 109820 1156)) (quadraticTree 6 9805481 146812 1156))) (quadraticTree 8 21531945 220796 1156)) (quadraticTree 9 115787561 516732 1156))
theorem rank_eq_66_36 : buildWUTables 66 36 = (baseRank_66_36, tailRank_66_36) := by decide +kernel
private theorem baseStats_66_36 : tailBase 66 36 = (38148, 1757987, 1449811, 87819875) := by decide +kernel
private theorem plateStats_66_36 : tailPlate 66 36 = (1156, 50677) := by decide +kernel
theorem groupStats_242_66_36 : statsWU 242 66 36 = (242760, 33268235, 10419640, 5474571795) :=
  statsWU_of_cached (by decide) baseStats_66_36 plateStats_66_36 (by decide +kernel)
theorem groupStats_243_66_36 : statsWU 243 66 36 = (243916, 33549143, 10470317, 5542832439) :=
  statsWU_of_cached (by decide) baseStats_66_36 plateStats_66_36 (by decide +kernel)
theorem groupStats_244_66_36 : statsWU 244 66 36 = (245072, 33831207, 10520994, 5611656055) :=
  statsWU_of_cached (by decide) baseStats_66_36 plateStats_66_36 (by decide +kernel)

def baseRank_83_38 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1793 3623 5496) (quad 9152 12885 16696 22282)) (n (quad 27978 33788 41359 49073) (quad 56932 66537 76314 86265))) (n (n (quad 97944 109821 121898 135682) (quad 149687 163915 179826 195978)) (n (quad 212373 230424 248733 267302) (quad 287497 307964 328705 351039)))) (n (n (n (quad 373656 396558 421017 445767) (quad 470810 497371 524228 551383)) (n (quad 580015 608946 638180 668848) (quad 699819 731095 763764 796736))) (n (n (quad 830018 864647 899583 934828) (quad 971379 1008234 1045403 1083830)) (n (quad 1122565 1161612 1201876 1242445) (quad 1283331 1325386 1367750 1410429))))) (n (n (n (n (quad 1454236 1498349 1542782 1588295) (quad 1634118 1680259 1727439 1774926)) (n (quad 1822736 1871537 1920649 1970082) (quad 2020465 2071156 2122173 2174092))) (n (n (quad 2226323 2278878 2332294 2386019) (quad 2440073 2494940 2550120 2605627)) (n (quad 2661906 2718495 2775416 2833061) (quad 2891020 2949309 3008281 3067564)))) (n (n (n (quad 3127182 3187435 3248003 3308904) (quad 3370399 3432206 3494351 3557042)) (n (quad 3620049 3683392 3747240 3811401) (quad 3875903 3940862 4006138 4071753))) (n (n (quad 4137784 4204129 4270818 4337875) (quad 4405250 4472967 4541011 4609371)) (n (quad 4678032 4747019 4816281 4885843) (quad 4955691 5025813 5096195 5166863)))))) (n (n (n (n (n (quad 5237765 5308927 5380336 5451979) (quad 5523844 5595919 5668192 5740652)) (n (quad 5813288 5886089 5959045 6032146) (quad 6105382 6178744 6252223 6325810))) (n (n (quad 6399497 6473276 6547139 6621079) (quad 6695089 6769162 6843292 6917473)) (n (quad 6991699 7065965 7140266 7214597) (quad 7288954 7363333 7437730 7512142)))) (n (n (n (quad 7586566 7660999 7735439 7809884) (quad 7884332 7958782 8033233 8107684)) (n (quad 8182135 8256586 8331037 8405488) (quad 8479939 8554390 8628841 8703292))) (quadraticTree 4 8777743 74451 0))) (quadraticTree 6 9968959 74451 0))) (quadraticTree 8 14733823 74451 0)) (quadraticTree 9 33793279 74451 0))
def tailRank_83_38 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45149 49557 54277 59324) (quad 64710 70450 76556 83044))) (n (n (quad 89925 97216 104928 113078) (quad 121677 130743 140286 150324)) (n (quad 160868 171935 183536 195689) (quad 208404 221699 235585 250079))))) (n (n (n (n (quad 265192 280942 297339 314401) (quad 332139 350570 369705 389562)) (n (quad 410151 431490 453590 476468) (quad 500135 524609 549900 576026))) (n (n (quad 602998 630833 659542 689143) (quad 719646 751069 783423 816725)) (n (quad 850986 886224 922449 959679) (quad 997925 1037204 1077527 1118912)))) (n (n (n (quad 1161369 1204916 1249564 1295330) (quad 1342225 1390267 1439466 1489840)) (n (quad 1541400 1594163 1648140 1703349) (quad 1759800 1817511 1876493 1936763))) (n (n (quad 1998332 2061218 2125431 2190989) (quad 2257903 2326190 2395861 2466933)) (n (quad 2539417 2613329 2688681 2765488) (quad 2843762 2923518 3004768 3087526)))))) (n (n (n (n (n (quad 3171805 3257618 3344978 3433898) (quad 3524390 3616466 3710138 3805417)) (n (quad 3902314 4000840 4101005 4202819) (quad 4306292 4411433 4518251 4626755))) (n (n (quad 4736953 4848853 4962463 5077790) (quad 5194841 5313623 5434142 5556404)) (n (quad 5680415 5806180 5933704 6062992) (quad 6194048 6326876 6461480 6597863)))) (n (n (n (quad 6736028 6875978 7017715 7161241) (quad 7306558 7453667 7602569 7753265)) (n (quad 7905755 8060039 8216117 8373989) (quad 8533655 8695115 8858369 9023417))) (quadraticTree 4 9190259 168636 1794))) (quadraticTree 6 12103715 197340 1794))) (quadraticTree 8 28350179 312156 1794)) (quadraticTree 9 166818275 771420 1794))
theorem rank_eq_83_38 : buildWUTables 83 38 = (baseRank_83_38, tailRank_83_38) := by decide +kernel
private theorem baseStats_83_38 : tailBase 83 38 = (74451, 4325633, 3550833, 272284649) := by decide +kernel
private theorem plateStats_83_38 : tailPlate 83 38 = (1794, 98657) := by decide +kernel
theorem groupStats_223_83_38 : statsWU 223 83 38 = (327405, 43027595, 17461470, 6612745295) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_233_83_38 : statsWU 233 83 38 = (345345, 47126885, 18448040, 7549581065) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_234_83_38 : statsWU 234 83 38 = (347139, 47546681, 18546697, 7647813329) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_235_83_38 : statsWU 235 83 38 = (348933, 47968271, 18645354, 7746886979) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_236_83_38 : statsWU 236 83 38 = (350727, 48391655, 18744011, 7846805603) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_254_83_38 : statsWU 254 83 38 = (383019, 56319341, 20519837, 9793921709) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_255_83_38 : statsWU 255 83 38 = (384813, 56776811, 20618494, 9910576559) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_256_83_38 : statsWU 256 83 38 = (386607, 57236075, 20717151, 10028148143) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_257_83_38 : statsWU 257 83 38 = (388401, 57697133, 20815808, 10146640049) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_258_83_38 : statsWU 258 83 38 = (390195, 58159985, 20914465, 10266055865) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_259_83_38 : statsWU 259 83 38 = (391989, 58624631, 21013122, 10386399179) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_260_83_38 : statsWU 260 83 38 = (393783, 59091071, 21111779, 10507673579) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_261_83_38 : statsWU 261 83 38 = (395577, 59559305, 21210436, 10629882653) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_262_83_38 : statsWU 262 83 38 = (397371, 60029333, 21309093, 10753029989) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_279_83_38 : statsWU 279 83 38 = (427869, 68294291, 22986262, 12993565559) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_280_83_38 : statsWU 280 83 38 = (429663, 68796611, 23084919, 13134215159) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_281_83_38 : statsWU 281 83 38 = (431457, 69300725, 23183576, 13275871193) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_282_83_38 : statsWU 282 83 38 = (433251, 69806633, 23282233, 13418537249) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_283_83_38 : statsWU 283 83 38 = (435045, 70314335, 23380890, 13562216915) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_284_83_38 : statsWU 284 83 38 = (436839, 70823831, 23479547, 13706913779) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_285_83_38 : statsWU 285 83 38 = (438633, 71335121, 23578204, 13852631429) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_286_83_38 : statsWU 286 83 38 = (440427, 71848205, 23676861, 13999373453) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_287_83_38 : statsWU 287 83 38 = (442221, 72363083, 23775518, 14147143439) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_288_83_38 : statsWU 288 83 38 = (444015, 72879755, 23874175, 14295944975) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_289_83_38 : statsWU 289 83 38 = (445809, 73398221, 23972832, 14445781649) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_290_83_38 : statsWU 290 83 38 = (447603, 73918481, 24071489, 14596657049) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_291_83_38 : statsWU 291 83 38 = (449397, 74440535, 24170146, 14748574763) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_292_83_38 : statsWU 292 83 38 = (451191, 74964383, 24268803, 14901538379) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_293_83_38 : statsWU 293 83 38 = (452985, 75490025, 24367460, 15055551485) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_294_83_38 : statsWU 294 83 38 = (454779, 76017461, 24466117, 15210617669) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_295_83_38 : statsWU 295 83 38 = (456573, 76546691, 24564774, 15366740519) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)

def baseRank_84_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1847 3734 5662) (quad 9432 13280 17207 22968)) (n (quad 28842 34830 42641 50597) (quad 58699 68610 78695 88955))) (n (n (quad 101007 113259 125712 139937) (quad 154385 169057 185478 202142)) (n (quad 219050 237681 256572 275724) (quad 296570 317690 339085 362142)))) (n (n (n (quad 385484 409112 434367 459915) (quad 485757 513188 540917 568945)) (n (quad 598521 628397 658574 690256) (quad 722238 754523 788268 822314))) (n (n (quad 856663 892429 928495 964866) (quad 1002609 1040653 1079002 1118680)) (n (quad 1158658 1198943 1240512 1282382) (quad 1324559 1367977 1411695 1455722))))) (n (n (n (n (quad 1500945 1546469 1592302 1639288) (quad 1686574 1734171 1782876 1831882)) (n (quad 1881199 1931581 1982263 2033258) (quad 2085273 2137589 2190218 2243824))) (n (n (quad 2297730 2351951 2407104 2462558) (quad 2518327 2574985 2631943 2689218)) (n (quad 2747337 2805757 2864494 2924032) (quad 2983870 3044027 3104940 3166154)))) (n (n (n (quad 3227687 3289933 3352479 3415346) (quad 3478881 3542717 3606874 3671656)) (n (quad 3736738 3802143 3868128 3934414) (quad 4001023 4068169 4135615 4203386))) (n (n (quad 4271649 4340213 4409102 4478440) (quad 4548078 4618043 4688412 4759082)) (n (quad 4830079 4901437 4973095 5045082) (quad 5117385 5189989 5262922 5336128)))))) (n (n (n (n (n (quad 5409635 5483429 5557496 5631823) (quad 5706397 5781205 5856235 5931475)) (n (quad 6006913 6082538 6158339 6234305) (quad 6310426 6386692 6463093 6539620))) (n (n (quad 6616264 6693016 6769868 6846812) (quad 6923840 7000945 7078120 7155358)) (n (quad 7232653 7309999 7387390 7464821) (quad 7542287 7619783 7697305 7774849)))) (n (n (n (quad 7852411 7929988 8007577 8085175) (quad 8162780 8240390 8318003 8395618)) (n (quad 8473234 8550850 8628466 8706082) (quad 8783698 8861314 8938930 9016546))) (quadraticTree 4 9094162 77616 0))) (quadraticTree 6 10336018 77616 0))) (quadraticTree 8 15303442 77616 0)) (quadraticTree 9 35173138 77616 0))
def tailRank_84_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64737 70492 76620 83134))) (n (n (quad 90049 97379 105139 113342) (quad 122004 131138 140759 150881)) (n (quad 161519 172686 184398 196668) (quad 209511 222941 236973 251620))))) (n (n (n (n (quad 266898 282820 299401 316655) (quad 334597 353240 372600 392690)) (n (quad 413525 435119 457487 480642) (quad 504600 529374 554979 581429))) (n (n (quad 608739 636922 665994 695968) (quad 726859 758681 791449 825176)) (n (quad 859878 895568 932261 969971) (quad 1008713 1048500 1089348 1131270)))) (n (n (n (quad 1174281 1218395 1263627 1309990) (quad 1357500 1406170 1456015 1507049)) (n (quad 1559287 1612742 1667430 1723364) (quad 1780559 1839029 1898789 1959852))) (n (n (quad 2022234 2085948 2151009 2217431) (quad 2285229 2354416 2425008 2497018)) (n (quad 2570461 2645351 2721703 2799530) (quad 2878848 2959670 3042011 3125885)))))) (n (n (n (n (n (quad 3211306 3298288 3386845 3476990) (quad 3568736 3662096 3757082 3853706)) (n (quad 3951980 4051915 4153522 4256812) (quad 4361795 4468481 4576880 4687001))) (n (n (quad 4798853 4912445 5027785 5144881) (quad 5263741 5384372 5506781 5630975)) (n (quad 5756960 5884742 6014327 6145720) (quad 6278926 6413950 6550796 6689468)))) (n (n (n (quad 6829970 6972305 7116476 7262486) (quad 7410337 7560031 7711570 7864955)) (n (quad 8020187 8177267 8336195 8496971) (quad 8659595 8824067 8990387 9158555))) (quadraticTree 4 9328571 171864 1848))) (quadraticTree 6 12300155 201432 1848))) (quadraticTree 8 28917371 319704 1848)) (quadraticTree 9 171080315 792792 1848))
theorem rank_eq_84_41 : buildWUTables 84 41 = (baseRank_84_41, tailRank_84_41) := by decide +kernel
private theorem baseStats_84_41 : tailBase 84 41 = (77616, 4566254, 3763186, 290956666) := by decide +kernel
private theorem plateStats_84_41 : tailPlate 84 41 = (1848, 103159) := by decide +kernel
theorem groupStats_254_84_41 : statsWU 254 84 41 = (393624, 57971606, 21403375, 10086467314) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_255_84_41 : statsWU 255 84 41 = (395472, 58442846, 21506534, 10206633514) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_256_84_41 : statsWU 256 84 41 = (397320, 58915934, 21609693, 10327744042) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_257_84_41 : statsWU 257 84 41 = (399168, 59390870, 21712852, 10449802594) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_268_84_41 : statsWU 268 84 41 = (419496, 64737134, 22847601, 11856073306) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_270_84_41 : statsWU 270 84 41 = (423192, 65733206, 23053919, 12124515634) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_273_84_41 : statsWU 273 84 41 = (428736, 67241174, 23363396, 12534686626) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_274_84_41 : statsWU 274 84 41 = (430584, 67747526, 23466555, 12673427074) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_275_84_41 : statsWU 275 84 41 = (432432, 68255726, 23569714, 12813182074) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_276_84_41 : statsWU 276 84 41 = (434280, 68765774, 23672873, 12953955322) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_277_84_41 : statsWU 277 84 41 = (436128, 69277670, 23776032, 13095750514) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_278_84_41 : statsWU 278 84 41 = (437976, 69791414, 23879191, 13238571346) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_279_84_41 : statsWU 279 84 41 = (439824, 70307006, 23982350, 13382421514) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_280_84_41 : statsWU 280 84 41 = (441672, 70824446, 24085509, 13527304714) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_281_84_41 : statsWU 281 84 41 = (443520, 71343734, 24188668, 13673224642) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_282_84_41 : statsWU 282 84 41 = (445368, 71864870, 24291827, 13820184994) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_284_84_41 : statsWU 284 84 41 = (449064, 72912686, 24498145, 14117241754) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_285_84_41 : statsWU 285 84 41 = (450912, 73439366, 24601304, 14267345554) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_286_84_41 : statsWU 286 84 41 = (452760, 73967894, 24704463, 14418504562) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_287_84_41 : statsWU 287 84 41 = (454608, 74498270, 24807622, 14570722474) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_288_84_41 : statsWU 288 84 41 = (456456, 75030494, 24910781, 14724002986) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_289_84_41 : statsWU 289 84 41 = (458304, 75564566, 25013940, 14878349794) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_290_84_41 : statsWU 290 84 41 = (460152, 76100486, 25117099, 15033766594) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_291_84_41 : statsWU 291 84 41 = (462000, 76638254, 25220258, 15190257082) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_292_84_41 : statsWU 292 84 41 = (463848, 77177870, 25323417, 15347824954) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_293_84_41 : statsWU 293 84 41 = (465696, 77719334, 25426576, 15506473906) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_309_84_41 : statsWU 309 84 41 = (495264, 86634086, 27077120, 18194899954) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)

def baseRank_104_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2808 5667 8576) (quad 14289 20101 26010 34716)) (n (quad 43566 52557 64335 76299) (quad 88445 103365 118510 133875))) (n (n (quad 151998 170382 189021 210399) (quad 232071 254030 278706 303706)) (n (quad 329022 357030 385389 414090) (quad 445455 477195 509300 544038)))) (n (n (n (quad 579172 614691 652809 691341) (quad 730275 771771 813696 856037)) (n (quad 900900 946204 991935 1040145) (quad 1088805 1137900 1189428 1241412))) (n (n (quad 1293836 1348644 1403911 1459620) (quad 1517661 1576161 1635103 1696324)) (n (quad 1758004 1820126 1884474 1949281) (quad 2014530 2081952 2149833 2218156))))) (n (n (n (n (quad 2288599 2359501 2430845 2504256) (quad 2578126 2652438 2728764 2805549)) (n (quad 2882776 2961964 3041611 3121700) (quad 3203697 3286153 3369051 3453804))) (n (n (quad 3539016 3624670 3712126 3800041) (quad 3888398 3978504 4069069 4160076)) (n (quad 4252779 4345941 4439545 4534792) (quad 4630498 4726646 4824384 4922581)))) (n (n (n (quad 5021220 5121396 5222031 5323108) (quad 5425669 5528689 5632151 5737044)) (n (quad 5842396 5948190 6055362 6162993) (quad 6271066 6380464 6490321 6600620))) (n (n (quad 6712191 6824221 6936693 7050384) (quad 7164534 7279126 7394884 7511101)) (n (quad 7627760 7745532 7863763 7982436) (quad 8102169 8222361 8342995 8464636)))))) (n (n (n (n (n (quad 8586736 8709278 8832774 8956729) (quad 9081126 9206424 9332181 9458380)) (n (quad 9585427 9712933 9840881 9969624) (quad 10098826 10228470 10358856 10489701))) (n (n (quad 10620988 10752964 10885399 11018276) (quad 11151789 11285761 11420175 11555172)) (n (quad 11690628 11826526 11962954 12099841) (quad 12237170 12374976 12513241 12651948)))) (n (n (n (quad 12791080 12930620 13070552 13210860) (quad 13351528 13492541 13633884 13775542)) (n (quad 13917501 14059747 14202266 14345045) (quad 14488071 14631331 14774813 14918505))) (n (n (quad 15062395 15206472 15350725 15495143) (quad 15639716 15784434 15929287 16074266)) (n (quad 16219362 16364566 16509870 16655266) (quad 16800746 16946303 17091930 17237620))))) (n (n (n (n (quad 17383367 17529165 17675008 17820891) (quad 17966809 18112757 18258731 18404727)) (n (quad 18550741 18696770 18842811 18988861) (quad 19134918 19280980 19427045 19573112))) (quadraticTree 4 19719180 146068 0)) (quadraticTree 5 22056268 146068 0)))) (quadraticTree 8 26730444 146068 0)) (quadraticTree 9 64123852 146068 0))
def tailRank_104_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141245 151521)) (n (quad 162345 173734 185706 198279) (quad 211470 225297 239778 254930))))) (n (n (n (n (quad 270771 287319 304591 322605) (quad 341379 360930 381276 402435)) (n (quad 424424 447261 470964 495550) (quad 521037 547443 574785 603081))) (n (n (quad 632349 662606 693870 726159) (quad 759490 793881 829350 865914)) (n (quad 903591 942399 982355 1023477) (quad 1065783 1109290 1154016 1199979)))) (n (n (n (quad 1247196 1295685 1345464 1396550) (quad 1448961 1502715 1557829 1614321)) (n (quad 1672209 1731510 1792242 1854423) (quad 1918070 1983201 2049834 2117986))) (n (n (quad 2187675 2258919 2331735 2406141) (quad 2482155 2559794 2639076 2720019)) (n (quad 2802640 2886957 2972988 3060750) (quad 3150261 3241539 3334601 3429465)))))) (n (n (n (n (n (quad 3526149 3624670 3725046 3827295) (quad 3931434 4037481 4145454 4255370)) (n (quad 4367247 4481103 4596955 4714821) (quad 4834719 4956666 5080680 5206779))) (n (n (quad 5334980 5465301 5597760 5732374) (quad 5869161 6008139 6149325 6292737)) (n (quad 6438393 6586310 6736506 6888999) (quad 7043806 7200945 7360434 7522290)))) (n (n (n (quad 7686530 7853171 8022229 8193720) (quad 8367660 8544064 8722947 8904324)) (n (quad 9088209 9274616 9463559 9655051) (quad 9849105 10045734 10244950 10446765))) (n (n (quad 10651191 10858239 11067920 11280245) (quad 11495224 11712867 11933184 12156184)) (n (quad 12381876 12610269 12841371 13075190) (quad 13311734 13551010 13793025 14037786))))) (n (n (n (n (quad 14285299 14535570 14788605 15044409) (quad 15302987 15564344 15828484 16095411)) (n (quad 16365129 16637641 16912950 17191059) (quad 17471970 17755685 18042206 18331534))) (quadraticTree 4 18623670 294945 2809)) (quadraticTree 5 23679870 339889 2809)))) (quadraticTree 8 35949582 429777 2809)) (quadraticTree 9 237658254 1148881 2809))
private def part_104_52_0A : BTree Int := (n (n (n (n (n (n (n (n (n (n (l (0)) (l (32))) (n (l (32)) (l (0)))) (n (n (l (32)) (l (32))) (n (l (0)) (l (32))))) (n (n (n (l (32)) (l (0))) (n (l (32)) (l (32)))) (n (n (l (0)) (l (32))) (n (l (32)) (l (0)))))) (n (n (n (n (l (32)) (l (32))) (n (l (0)) (l (32)))) (n (n (l (32)) (l (0))) (n (l (31)) (l (30))))) (n (n (n (l (-2)) (l (29))) (n (l (28)) (l (-4)))) (n (n (l (27)) (l (26))) (n (l (-6)) (l (25))))))) (n (n (n (n (n (l (24)) (l (-8))) (n (l (23)) (l (22)))) (n (n (l (-10)) (l (21))) (n (l (20)) (l (-12))))) (n (n (n (l (19)) (l (18))) (n (l (-14)) (l (17)))) (n (n (l (16)) (l (-16))) (n (l (15)) (l (14)))))) (n (n (n (n (l (-18)) (l (13))) (n (l (12)) (l (-20)))) (n (n (l (11)) (l (10))) (n (l (-21)) (l (11))))) (n (n (n (l (10)) (l (-21))) (n (l (11)) (l (10)))) (n (n (l (-21)) (l (11))) (n (l (10)) (l (-21)))))))) (n (n (n (n (n (n (l (10)) (l (9))) (n (l (-21)) (l (9)))) (n (n (l (8)) (l (-21))) (n (l (8)) (l (7))))) (n (n (n (l (-21)) (l (7))) (n (l (6)) (l (-21)))) (n (n (l (6)) (l (5))) (n (l (-21)) (l (5)))))) (n (n (n (n (l (4)) (l (-21))) (n (l (4)) (l (3)))) (n (n (l (-21)) (l (4))) (n (l (3)) (l (-21))))) (n (n (n (l (3)) (l (3))) (n (l (-20)) (l (2)))) (n (n (l (2)) (l (-19))) (n (l (2)) (l (1))))))) (n (n (n (n (n (l (-19)) (l (2))) (n (l (1)) (l (-19)))) (n (n (l (1)) (l (1))) (n (l (-18)) (l (0))))) (n (n (n (l (0)) (l (-17))) (n (l (0)) (l (-1)))) (n (n (l (-17)) (l (0))) (n (l (-1)) (l (-17)))))) (n (n (n (n (l (-1)) (l (-1))) (n (l (-16)) (l (-2)))) (n (n (l (-2)) (l (-15))) (n (l (-2)) (l (-3))))) (n (n (n (l (-15)) (l (-2))) (n (l (-3)) (l (-15)))) (n (n (l (-3)) (l (-3))) (n (l (-14)) (l (-4))))))))) (n (n (n (n (n (n (n (l (-4)) (l (-13))) (n (l (-4)) (l (-5)))) (n (n (l (-13)) (l (-4))) (n (l (-5)) (l (-13))))) (n (n (n (l (-5)) (l (-5))) (n (l (-12)) (l (-6)))) (n (n (l (-6)) (l (-11))) (n (l (-6)) (l (-7)))))) (n (n (n (n (l (-11)) (l (-6))) (n (l (-7)) (l (-11)))) (n (n (l (-7)) (l (-7))) (n (l (-10)) (l (-8))))) (n (n (n (l (-8)) (l (-9))) (n (l (-8)) (l (-9)))) (n (n (l (-9)) (l (-8))) (n (l (-9)) (l (-9))))))) (n (n (n (n (n (l (-8)) (l (-8))) (n (l (-8)) (l (-8)))) (n (n (l (-8)) (l (-7))) (n (l (-7)) (l (-8))))) (n (n (n (l (-7)) (l (-6))) (n (l (-7)) (l (-7)))) (n (n (l (-6)) (l (-6))) (n (l (-6)) (l (-6)))))) (n (n (n (n (l (-6)) (l (-5))) (n (l (-5)) (l (-6)))) (n (n (l (-5)) (l (-4))) (n (l (-5)) (l (-5))))) (n (n (n (l (-4)) (l (-4))) (n (l (-4)) (l (-4)))) (n (n (l (-4)) (l (-3))) (n (l (-3)) (l (-4)))))))) (n (n (n (n (n (n (l (-3)) (l (-2))) (n (l (-3)) (l (-3)))) (n (n (l (-2)) (l (-2))) (n (l (-2)) (l (-2))))) (n (n (n (l (-2)) (l (-1))) (n (l (-1)) (l (-2)))) (n (n (l (-1)) (l (0))) (n (l (-1)) (l (-1)))))) (BTree.mkConst 0 4)) (BTree.mkConst 0 5)))) (BTree.mkConst 0 8)) (BTree.mkConst 0 9))
private def part_104_52_0B : BTree Int := (n (n (n (n (n (n (n (n (n (n (l (0)) (l (528))) (BTree.mkConst 0 1)) (BTree.mkConst 0 2)) (BTree.mkConst 0 3)) (BTree.mkConst 0 4)) (BTree.mkConst 0 5)) (n (n (n (n (n (n (l (0)) (l (1))) (n (l (1)) (l (0)))) (n (n (l (2)) (l (2))) (n (l (0)) (l (3))))) (n (n (n (l (3)) (l (0))) (n (l (4)) (l (4)))) (n (n (l (0)) (l (5))) (n (l (5)) (l (0)))))) (n (n (n (n (l (6)) (l (6))) (n (l (0)) (l (7)))) (n (n (l (7)) (l (-1))) (n (l (7)) (l (7))))) (n (n (n (l (-1)) (l (7))) (n (l (7)) (l (-2)))) (n (n (l (8)) (l (7))) (n (l (-3)) (l (8))))))) (n (n (n (n (n (l (8)) (l (-4))) (n (l (8)) (l (8)))) (n (n (l (-4)) (l (8))) (n (l (8)) (l (-5))))) (n (n (n (l (9)) (l (8))) (n (l (-6)) (l (9)))) (n (n (l (9)) (l (-7))) (n (l (9)) (l (9)))))) (n (n (n (n (l (-7)) (l (9))) (n (l (9)) (l (-8)))) (n (n (l (10)) (l (9))) (n (l (-9)) (l (10))))) (n (n (n (l (10)) (l (-10))) (n (l (10)) (l (10)))) (n (n (l (-10)) (l (10))) (n (l (10)) (l (-11))))))))) (n (n (n (n (n (n (n (l (11)) (l (10))) (n (l (-12)) (l (11)))) (n (n (l (11)) (l (-13))) (n (l (11)) (l (11))))) (n (n (n (l (-13)) (l (11))) (n (l (11)) (l (-14)))) (n (n (l (12)) (l (11))) (n (l (-15)) (l (12)))))) (n (n (n (n (l (12)) (l (-16))) (n (l (12)) (l (12)))) (n (n (l (-16)) (l (12))) (n (l (12)) (l (-17))))) (n (n (n (l (13)) (l (12))) (n (l (-18)) (l (13)))) (n (n (l (13)) (l (-19))) (n (l (13)) (l (13))))))) (n (n (n (n (n (l (-19)) (l (-20))) (n (l (-20)) (l (-20)))) (n (n (l (-20)) (l (-21))) (n (l (-21)) (l (-21))))) (n (n (n (l (-21)) (l (-22))) (n (l (-22)) (l (-22)))) (n (n (l (-22)) (l (-23))) (n (l (-23)) (l (-23)))))) (n (n (n (n (l (-23)) (l (-24))) (n (l (-24)) (l (-24)))) (n (n (l (-24)) (l (-24))) (n (l (-23)) (l (-22))))) (n (n (n (l (-21)) (l (-21))) (n (l (-20)) (l (-19)))) (n (n (l (-18)) (l (-18))) (n (l (-17)) (l (-16)))))))) (n (n (n (n (n (n (l (-15)) (l (-15))) (n (l (-14)) (l (-13)))) (n (n (l (-12)) (l (-12))) (n (l (-11)) (l (-10))))) (n (n (n (l (-9)) (l (-9))) (n (l (-8)) (l (-7)))) (n (n (l (-6)) (l (-6))) (n (l (-5)) (l (-4)))))) (n (n (n (n (l (-3)) (l (-3))) (n (l (-2)) (l (-1)))) (BTree.mkConst 0 2)) (BTree.mkConst 0 3))) (BTree.mkConst 0 5)))) (BTree.mkConst 0 8)) (BTree.mkConst 0 9))
private theorem part_104_52_0 :
    upperLayers 104 52 72 32 (BTree.mkConst (0 : Int) TDEPTH) (BTree.mkConst (0 : Int) TDEPTH) = (part_104_52_0A, part_104_52_0B) := by decide +kernel
private theorem step_part_104_52_0 :
    buildWUTables.loopQ 104 52 104 (BTree.mkConst (0 : Int) TDEPTH) (BTree.mkConst (0 : Int) TDEPTH) =
      buildWUTables.loopQ 104 52 72 part_104_52_0A part_104_52_0B := by
  have hs := loopQ_split 104 52 72 32 (BTree.mkConst (0 : Int) TDEPTH) (BTree.mkConst (0 : Int) TDEPTH)
  rw [part_104_52_0] at hs
  exact hs
theorem rank_eq_104_52 : buildWUTables 104 52 = (baseRank_104_52, tailRank_104_52) := by
  unfold buildWUTables
  dsimp only
  rw [step_part_104_52_0]
  decide +kernel
private theorem baseStats_104_52 : tailBase 104 52 = (146068, 10662964, 8788884, 842520224) := by decide +kernel
private theorem plateStats_104_52 : tailPlate 104 52 = (2809, 194298) := by decide +kernel
theorem groupStats_260_104_52 : statsWU 260 104 52 = (587081, 90927330, 39293670, 16356475538) :=
  statsWU_of_cached (by decide) baseStats_104_52 plateStats_104_52 (by decide +kernel)

end Koala7000.Anchor25QCert
