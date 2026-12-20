import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_49_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 649 1321 2016) (quad 3356 4739 6165 8229)) (n (quad 10353 12537 15349 18235) (quad 21195 24770 28430 32175))) (n (n (quad 36519 40956 45486 50596) (quad 55804 61110 66974 72938)) (n (quad 79002 85599 92296 99093) (quad 106398 113802 121307 129294)))) (n (n (n (quad 137380 145567 154211 162953) (quad 171797 181072 190445 199920)) (n (quad 209801 219779 229860 240321) (quad 250879 261540 272556 283668))) (n (n (quad 294884 306429 318070 329815) (quad 341864 354008 366257 378784)) (n (quad 391406 404133 417113 430187) (quad 443367 456774 470275 483882))))) (n (n (n (n (quad 497691 511593 525602 539787) (quad 554065 568450 582986 597614)) (n (quad 612350 627211 642164 657225) (quad 672386 687639 702976 718390))) (n (n (quad 733874 749421 765025 780680) (quad 796380 812120 827895 843700)) (n (quad 859531 875384 891255 907141) (quad 923039 938946 954860 970779)))) (n (n (n (quad 986701 1002625 1018550 1034475) (quad 1050400 1066325 1082250 1098175)) (n (quad 1114100 1130025 1145950 1161875) (quad 1177800 1193725 1209650 1225575))) (quadraticTree 4 1241500 15925 0)))) (quadraticTree 7 1496300 15925 0)) (quadraticTree 8 3534700 15925 0)) (quadraticTree 9 7611500 15925 0))
def tailRank_49_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9089 10437) (quad 11927 13568 15368 17336)))) (n (n (n (quad 19480 21809 24331 27055) (quad 29989 33142 36522 40138)) (n (quad 43998 48111 52485 57129) (quad 62051 67260 72764 78572))) (n (n (quad 84692 91133 97903 105011) (quad 112465 120274 128446 136990)) (n (quad 145914 155227 164937 175053) (quad 185583 196536 207920 219744))))) (n (n (n (n (quad 232016 244745 257939 271607) (quad 285757 300398 315538 331186)) (n (quad 347350 364039 381261 399025) (quad 417339 436211 455649 475660))) (n (n (quad 496251 517429 539200 561570) (quad 584545 608130 632330 657150)) (n (quad 682594 708666 735370 762709) (quad 790686 819304 848565 878471)))) (n (n (n (quad 909024 940225 972075 1004575) (quad 1037725 1071525 1105975 1141075)) (n (quad 1176825 1213225 1250275 1287975) (quad 1326325 1365325 1404975 1445275))) (quadraticTree 4 1486225 41600 650)))) (quadraticTree 7 2229825 52000 650)) (quadraticTree 8 14169025 135200 650)) (quadraticTree 9 69996225 301600 650))
theorem rank_eq_49_25 : buildWUTables 49 25 = (baseRank_49_25, tailRank_49_25) := by decide +kernel
private theorem baseStats_49_25 : tailBase 49 25 = (15925, 542100, 447200, 20033000) := by decide +kernel
private theorem plateStats_49_25 : tailPlate 49 25 = (650, 21125) := by decide +kernel
theorem groupStats_178_49_25 : statsWU 178 49 25 = (100425, 10132850, 3193450, 1227580250) :=
  statsWU_of_cached (by decide) baseStats_49_25 plateStats_49_25 (by decide +kernel)
theorem groupStats_179_49_25 : statsWU 179 49 25 = (101075, 10249200, 3214575, 1248406900) :=
  statsWU_of_cached (by decide) baseStats_49_25 plateStats_49_25 (by decide +kernel)

def baseRank_67_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1177 2383 3624) (quad 6032 8501 11032 14722)) (n (quad 18498 22364 27375 32497) (quad 37732 44097 50594 57225))) (n (n (quad 64968 72861 80906 90042) (quad 99343 108811 119346 130058)) (n (quad 140949 152880 164997 177302) (quad 190617 204124 217825 232503)))) (n (n (n (quad 247377 262449 278465 294679) (quad 311096 328421 345948 363679)) (n (quad 382285 401092 420108 439960) (quad 460017 480281 501348 522617))) (n (n (quad 544098 566342 588792 611452) (quad 634842 658435 682243 706741)) (n (quad 731446 756364 781939 807718) (quad 833715 860329 887151 914189))))) (n (n (n (n (quad 941811 969638 997686 1026278) (quad 1055079 1084099 1113630 1143367)) (n (quad 1173328 1203760 1234402 1265266) (quad 1296568 1328077 1359813 1391947))) (n (n (quad 1424292 1456862 1489797 1522940) (quad 1556313 1590011 1623921 1658059)) (n (quad 1692489 1727128 1762000 1797124) (quad 1832461 1868029 1903816 1939814)))) (n (n (n (quad 1976010 2012424 2049016 2085805) (quad 2122780 2159932 2197249 2234752)) (n (quad 2272400 2310213 2348181 2386294) (quad 2424542 2462916 2501407 2540006))) (n (n (quad 2578705 2617496 2656371 2695323) (quad 2734345 2773430 2812572 2851765)) (n (quad 2891003 2930281 2969594 3008937) (quad 3048306 3087697 3127106 3166530)))))) (n (n (n (n (n (quad 3205966 3245411 3284863 3324320) (quad 3363780 3403242 3442705 3482168)) (n (quad 3521631 3561094 3600557 3640020) (quad 3679483 3718946 3758409 3797872))) (quadraticTree 4 3837335 39463 0)) (quadraticTree 5 4468743 39463 0)) (quadraticTree 6 5731559 39463 0))) (quadraticTree 8 8257191 39463 0)) (quadraticTree 9 18359719 39463 0))
def tailRank_67_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19568 21942 24523 27323) (quad 30351 33620 37139 40921)) (n (quad 44975 49315 53949 58892) (quad 64152 69744 75676 81963))) (n (n (quad 88613 95641 103055 110870) (quad 119094 127742 136822 146349)) (n (quad 156331 166783 177713 189136) (quad 201060 213500 226464 239967))))) (n (n (n (n (quad 254017 268629 283811 299578) (quad 315938 332906 350490 368705)) (n (quad 387559 407067 427237 448084) (quad 469616 491848 514788 538451))) (n (n (quad 562845 587985 613879 640542) (quad 667982 696214 725246 755093)) (n (quad 785763 817271 849625 882840) (quad 916924 951892 987752 1024518)))) (n (n (n (quad 1062199 1100808 1140354 1180850) (quad 1222305 1264731 1308138 1352537)) (n (quad 1397938 1444352 1491789 1540259) (quad 1589772 1640337 1691963 1744659))) (n (n (quad 1798433 1853293 1909247 1966302) (quad 2024465 2083743 2144142 2205668)) (n (quad 2268327 2332124 2397064 2463152) (quad 2530392 2598788 2668344 2739063)))))) (n (n (n (n (n (quad 2810948 2884002 2958227 3033625) (quad 3110198 3187947 3266873 3346977)) (n (quad 3428259 3510719 3594357 3679173) (quad 3765167 3852339 3940689 4030217))) (quadraticTree 4 4120923 91884 1178)) (quadraticTree 5 5732427 110732 1178)) (quadraticTree 6 9860139 148428 1178))) (quadraticTree 8 21734379 223820 1178)) (quadraticTree 9 117482219 525388 1178))
theorem rank_eq_67_30 : buildWUTables 67 30 = (baseRank_67_30, tailRank_67_30) := by decide +kernel
private theorem baseStats_67_30 : tailBase 67 30 = (39463, 1845337, 1511901, 93576197) := by decide +kernel
private theorem plateStats_67_30 : tailPlate 67 30 = (1178, 52173) := by decide +kernel
theorem groupStats_173_67_30 : statsWU 173 67 30 = (165509, 16970857, 7094412, 2028886481) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_174_67_30 : statsWU 174 67 30 = (166687, 17175829, 7146585, 2064551609) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_178_67_30 : statsWU 178 67 30 = (171399, 18007497, 7355277, 2211346901) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_179_67_30 : statsWU 179 67 30 = (172577, 18218359, 7407450, 2249091199) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_180_67_30 : statsWU 180 67 30 = (173755, 18430399, 7459623, 2287258399) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_181_67_30 : statsWU 181 67 30 = (174933, 18643617, 7511796, 2325850857) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_182_67_30 : statsWU 182 67 30 = (176111, 18858013, 7563969, 2364870929) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_183_67_30 : statsWU 183 67 30 = (177289, 19073587, 7616142, 2404320971) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_184_67_30 : statsWU 184 67 30 = (178467, 19290339, 7668315, 2444203339) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_185_67_30 : statsWU 185 67 30 = (179645, 19508269, 7720488, 2484520389) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_187_67_30 : statsWU 187 67 30 = (182001, 19947663, 7824834, 2566467959) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_188_67_30 : statsWU 188 67 30 = (183179, 20169127, 7877007, 2608103191) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_189_67_30 : statsWU 189 67 30 = (184357, 20391769, 7929180, 2650182529) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_190_67_30 : statsWU 190 67 30 = (185535, 20615589, 7981353, 2692708329) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_191_67_30 : statsWU 191 67 30 = (186713, 20840587, 8033526, 2735682947) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_192_67_30 : statsWU 192 67 30 = (187891, 21066763, 8085699, 2779108739) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_193_67_30 : statsWU 193 67 30 = (189069, 21294117, 8137872, 2822988061) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_194_67_30 : statsWU 194 67 30 = (190247, 21522649, 8190045, 2867323269) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_195_67_30 : statsWU 195 67 30 = (191425, 21752359, 8242218, 2912116719) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_196_67_30 : statsWU 196 67 30 = (192603, 21983247, 8294391, 2957370767) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_250_67_30 : statsWU 250 67 30 = (256215, 36200529, 11111733, 6150385709) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_251_67_30 : statsWU 251 67 30 = (257393, 36496207, 11163906, 6224600887) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_252_67_30 : statsWU 252 67 30 = (258571, 36793063, 11216079, 6299408599) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_253_67_30 : statsWU 253 67 30 = (259749, 37091097, 11268252, 6374811201) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_254_67_30 : statsWU 254 67 30 = (260927, 37390309, 11320425, 6450811049) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_255_67_30 : statsWU 255 67 30 = (262105, 37690699, 11372598, 6527410499) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_256_67_30 : statsWU 256 67 30 = (263283, 37992267, 11424771, 6604611907) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)

def baseRank_68_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1223 2478 3766) (quad 6272 8840 11471 15312)) (n (quad 19242 23262 28481 33813) (quad 39259 45890 52655 59555))) (n (n (quad 67623 75843 84216 93737) (quad 103425 113281 124262 135422)) (n (quad 146762 159201 171828 184644) (quad 198530 212610 226885 242198)))) (n (n (n (quad 257708 273416 290127 307036) (quad 324144 342220 360493 378967)) (n (quad 398372 417975 437779 458479) (quad 479376 500476 522435 544592))) (n (n (quad 566952 590136 613517 637103) (quad 661476 686047 710823 736351)) (n (quad 762076 788008 814655 841500) (quad 868552 896284 924213 952351))))) (n (n (n (n (quad 981132 1010111 1039299 1069095) (quad 1099088 1129292 1160067 1191040)) (n (quad 1222224 1253944 1285861 1317991) (quad 1350620 1383447 1416487 1449991))) (n (n (quad 1483692 1517608 1551951 1586492) (quad 1621248 1656396 1691741 1727303)) (n (quad 1763220 1799335 1835667 1872319) (quad 1909168 1946236 1983587 2021136)))) (n (n (n (quad 2058904 2096920 2135133 2173567) (quad 2212212 2251055 2290119 2329359)) (n (quad 2368797 2408422 2448223 2488189) (quad 2528310 2568576 2608977 2649504))) (n (n (quad 2690148 2730900 2771752 2812696) (quad 2853724 2894829 2936004 2977242)) (n (quad 3018537 3059883 3101274 3142705) (quad 3184171 3225667 3267189 3308733)))))) (n (n (n (n (n (quad 3350295 3391872 3433461 3475059) (quad 3516664 3558274 3599887 3641502)) (n (quad 3683118 3724734 3766350 3807966) (quad 3849582 3891198 3932814 3974430))) (quadraticTree 4 4016046 41616 0)) (quadraticTree 5 4681902 41616 0)) (quadraticTree 6 6013614 41616 0))) (quadraticTree 8 8677038 41616 0)) (quadraticTree 9 19330734 41616 0))
def tailRank_68_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27338) (quad 30378 33662 37203 41011)) (n (quad 45099 49478 54160 59156) (quad 64479 70139 76149 82520))) (n (n (quad 89264 96392 103917 111849) (quad 120201 128984 138210 147890)) (n (quad 158037 168661 179775 191390) (quad 203518 216170 229359 243095))))) (n (n (n (n (quad 257391 272258 287708 303752) (quad 320403 337671 355569 374108)) (n (quad 393300 413156 433689 454909) (quad 476829 499460 522814 546902))) (n (n (quad 571737 597329 623691 650834) (quad 678770 707510 737067 767451)) (n (quad 798675 830750 863688 897500) (quad 932199 967795 1004301 1041728)))) (n (n (n (quad 1080088 1119392 1159653 1200881) (quad 1243089 1286288 1330490 1375706)) (n (quad 1421948 1469227 1517554 1566940) (quad 1617395 1668929 1721552 1775273))) (n (n (quad 1830101 1886045 1943113 2001313) (quad 2060653 2121140 2182781 2245583)) (n (quad 2309552 2374694 2441015 2508520) (quad 2577214 2647102 2718188 2790476)))))) (n (n (n (n (n (quad 2863970 2938673 3014588 3091718) (quad 3170065 3249631 3330418 3412427)) (n (quad 3495659 3580115 3665795 3752699) (quad 3840827 3930179 4020755 4112555))) (quadraticTree 4 4205579 94248 1224)) (quadraticTree 5 5860427 113832 1224)) (quadraticTree 6 10110155 153000 1224))) (quadraticTree 8 22369739 231336 1224)) (quadraticTree 9 121543115 544680 1224))
theorem rank_eq_68_33 : buildWUTables 68 33 = (baseRank_68_33, tailRank_68_33) := by decide +kernel
private theorem baseStats_68_33 : tailBase 68 33 = (41616, 1976658, 1629178, 101765094) := by decide +kernel
private theorem plateStats_68_33 : tailPlate 68 33 = (1224, 55267) := by decide +kernel
theorem groupStats_244_68_33 : statsWU 244 68 33 = (258264, 35773746, 11411437, 5939706534) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_245_68_33 : statsWU 245 68 33 = (259488, 36073626, 11466704, 6013177134) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_246_68_33 : statsWU 246 68 33 = (260712, 36374730, 11521971, 6087248718) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_247_68_33 : statsWU 247 68 33 = (261936, 36677058, 11577238, 6161923734) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_248_68_33 : statsWU 248 68 33 = (263160, 36980610, 11632505, 6237204630) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_251_68_33 : statsWU 251 68 33 = (266832, 37898610, 11798306, 6466707078) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_252_68_33 : statsWU 252 68 33 = (268056, 38207058, 11853573, 6544435974) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)

def baseRank_87_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1973 3986 6043) (quad 10065 14168 18353 24495)) (n (quad 30754 37132 45455 53929) (quad 62556 73113 83852 94775))) (n (n (quad 107610 120655 133912 149060) (quad 164443 180063 197550 215294)) (n (quad 233297 253140 273259 293656) (quad 315863 338362 361155 385725)))) (n (n (n (quad 410600 435782 462705 489943) (quad 517498 546755 576334 606237)) (n (quad 637800 669689 701906 735739) (quad 769900 804393 840456 876850))) (n (n (quad 913577 951830 990413 1029333) (quad 1069730 1110460 1151526 1194025)) (n (quad 1236855 1280025 1324579 1369467) (quad 1414694 1461261 1508160 1555402))))) (n (n (n (n (quad 1603935 1652803 1702013 1752470) (quad 1803260 1854396 1906730 1959400)) (n (quad 2012415 2066584 2121087 2175939) (quad 2231896 2288190 2344832 2402535))) (n (n (quad 2460573 2518963 2578365 2638105) (quad 2698196 2759255 2820650 2882400)) (n (quad 2945069 3008077 3071439 3135676) (quad 3200250 3265182 3330940 3397038)))) (n (n (n (quad 3463493 3530730 3598305 3666241) (quad 3734910 3803920 3873290 3943349)) (n (quad 4013747 4084509 4155911 4227655) (quad 4299762 4372465 4445508 4518918))) (n (n (quad 4592875 4667175 4741841 4817010) (quad 4892520 4968400 5044734 5121412)) (n (quad 5198459 5275916 5353715 5431887) (quad 5510420 5589298 5668548 5748115)))))) (n (n (n (n (n (quad 5828026 5908266 5988822 6069679) (quad 6150865 6232324 6314084 6396131)) (n (quad 6478451 6561031 6643858 6726919) (quad 6810202 6893695 6977386 7061264))) (n (n (quad 7145318 7229537 7313911 7398430) (quad 7483084 7567864 7652761 7737766)) (n (quad 7822871 7908068 7993349 8078707) (quad 8164135 8249626 8335174 8420773)))) (n (n (n (quad 8506417 8592101 8677820 8763569) (quad 8849344 8935141 9020956 9106786)) (n (quad 9192628 9278479 9364337 9450200) (quad 9536066 9621934 9707803 9793672))) (quadraticTree 4 9879541 85869 0))) (quadraticTree 6 11253445 85869 0))) (quadraticTree 8 16749061 85869 0)) (quadraticTree 9 38731525 85869 0))
def tailRank_87_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64737 70492 76620 83134))) (n (n (quad 90050 97381 105144 113351) (quad 122020 131163 140797 150935)) (n (quad 161594 172786 184529 196835) (quad 209721 223200 237289 252000))))) (n (n (n (n (quad 267351 283354 300026 317380) (quad 335433 354197 373690 393924)) (n (quad 414916 436679 459230 482581) (quad 506750 531749 557595 584301))) (n (n (quad 611884 640356 669735 700033) (quad 731267 763450 796599 830726)) (n (quad 865849 901980 939136 977330) (quad 1016579 1056895 1098296 1140794)))) (n (n (n (quad 1184406 1229145 1275028 1322067) (quad 1370280 1419679 1470281 1522099)) (n (quad 1575150 1629446 1685005 1741839) (quad 1799965 1859396 1920149 1982236))) (n (n (quad 2045675 2110478 2176662 2244240) (quad 2313229 2383641 2455494 2528800)) (n (quad 2603576 2679835 2757594 2836865) (quad 2917666 3000009 3083911 3169385)))))) (n (n (n (n (n (quad 3256447 3345110 3435390 3527300) (quad 3620855 3716069 3812956 3911530)) (n (quad 4011805 4113794 4217510 4322966) (quad 4430174 4539146 4649894 4762429))) (n (n (quad 4876762 4992904 5110865 5230655) (quad 5352284 5475761 5601095 5728295)) (n (quad 5857369 5988325 6121171 6255914) (quad 6392561 6531119 6671594 6813992)))) (n (n (n (quad 6958319 7104580 7252780 7402924) (quad 7555016 7709060 7865060 8023019)) (n (quad 8182940 8344826 8508679 8674501) (quad 8842294 9012059 9183797 9357509))) (quadraticTree 4 9533195 177660 1974))) (quadraticTree 6 12612635 209244 1974))) (quadraticTree 8 29983835 335580 1974)) (quadraticTree 9 180323675 840924 1974))
theorem rank_eq_87_41 : buildWUTables 87 41 = (baseRank_87_41, tailRank_87_41) := by decide +kernel
private theorem baseStats_87_41 : tailBase 87 41 = (85869, 5233403, 4305553, 345455593) := by decide +kernel
private theorem plateStats_87_41 : tailPlate 87 41 = (1974, 113995) := by decide +kernel
theorem groupStats_259_87_41 : statsWU 259 87 41 = (427371, 64313249, 24026688, 11417974939) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_260_87_41 : statsWU 260 87 41 = (429345, 64826489, 24140683, 11551417339) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_261_87_41 : statsWU 261 87 41 = (431319, 65341703, 24254678, 11685888193) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_262_87_41 : statsWU 262 87 41 = (433293, 65858891, 24368673, 11821391449) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_263_87_41 : statsWU 263 87 41 = (435267, 66378053, 24482668, 11957931055) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_264_87_41 : statsWU 264 87 41 = (437241, 66899189, 24596663, 12095510959) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_265_87_41 : statsWU 265 87 41 = (439215, 67422299, 24710658, 12234135109) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_266_87_41 : statsWU 266 87 41 = (441189, 67947383, 24824653, 12373807453) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_267_87_41 : statsWU 267 87 41 = (443163, 68474441, 24938648, 12514531939) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_268_87_41 : statsWU 268 87 41 = (445137, 69003473, 25052643, 12656312515) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_269_87_41 : statsWU 269 87 41 = (447111, 69534479, 25166638, 12799153129) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_270_87_41 : statsWU 270 87 41 = (449085, 70067459, 25280633, 12943057729) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_271_87_41 : statsWU 271 87 41 = (451059, 70602413, 25394628, 13088030263) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_272_87_41 : statsWU 272 87 41 = (453033, 71139341, 25508623, 13234074679) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_273_87_41 : statsWU 273 87 41 = (455007, 71678243, 25622618, 13381194925) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_274_87_41 : statsWU 274 87 41 = (456981, 72219119, 25736613, 13529394949) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_275_87_41 : statsWU 275 87 41 = (458955, 72761969, 25850608, 13678678699) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_276_87_41 : statsWU 276 87 41 = (460929, 73306793, 25964603, 13829050123) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_277_87_41 : statsWU 277 87 41 = (462903, 73853591, 26078598, 13980513169) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_278_87_41 : statsWU 278 87 41 = (464877, 74402363, 26192593, 14133071785) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_279_87_41 : statsWU 279 87 41 = (466851, 74953109, 26306588, 14286729919) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_280_87_41 : statsWU 280 87 41 = (468825, 75505829, 26420583, 14441491519) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_281_87_41 : statsWU 281 87 41 = (470799, 76060523, 26534578, 14597360533) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_282_87_41 : statsWU 282 87 41 = (472773, 76617191, 26648573, 14754340909) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_283_87_41 : statsWU 283 87 41 = (474747, 77175833, 26762568, 14912436595) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_284_87_41 : statsWU 284 87 41 = (476721, 77736449, 26876563, 15071651539) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_285_87_41 : statsWU 285 87 41 = (478695, 78299039, 26990558, 15231989689) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_286_87_41 : statsWU 286 87 41 = (480669, 78863603, 27104553, 15393454993) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_287_87_41 : statsWU 287 87 41 = (482643, 79430141, 27218548, 15556051399) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_288_87_41 : statsWU 288 87 41 = (484617, 79998653, 27332543, 15719782855) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_289_87_41 : statsWU 289 87 41 = (486591, 80569139, 27446538, 15884653309) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_290_87_41 : statsWU 290 87 41 = (488565, 81141599, 27560533, 16050666709) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_291_87_41 : statsWU 291 87 41 = (490539, 81716033, 27674528, 16217827003) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_292_87_41 : statsWU 292 87 41 = (492513, 82292441, 27788523, 16386138139) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_293_87_41 : statsWU 293 87 41 = (494487, 82870823, 27902518, 16555604065) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_294_87_41 : statsWU 294 87 41 = (496461, 83451179, 28016513, 16726228729) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_295_87_41 : statsWU 295 87 41 = (498435, 84033509, 28130508, 16898016079) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_296_87_41 : statsWU 296 87 41 = (500409, 84617813, 28244503, 17070970063) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_297_87_41 : statsWU 297 87 41 = (502383, 85204091, 28358498, 17245094629) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_298_87_41 : statsWU 298 87 41 = (504357, 85792343, 28472493, 17420393725) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)

def baseRank_88_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2024 4091 6200) (quad 10329 14541 18834 25140)) (n (quad 31566 38109 46655 55355) (quad 64205 75045 86070 97275))) (n (n (quad 110454 123846 137445 152999) (quad 168791 184814 202770 220986)) (n (quad 239454 259830 280485 301410) (quad 324215 347315 370700 395934)))) (n (n (n (quad 421476 447315 474969 502941) (quad 531219 561275 591656 622349)) (n (quad 654780 687540 720615 755385) (quad 790485 825900 862965 900360))) (n (n (quad 938070 977385 1017030 1056990) (quad 1098510 1140360 1182525 1226205)) (n (quad 1270215 1314540 1360335 1406460) (quad 1452900 1500765 1548960 1597470))))) (n (n (n (n (quad 1647360 1697580 1748115 1799985) (quad 1852185 1904700 1958505 2012640)) (n (quad 2067090 2122785 2178810 2235150) (quad 2292690 2350560 2408745 2468085))) (n (n (quad 2527755 2587740 2648835 2710260) (quad 2772000 2834805 2897940 2961390)) (n (quad 3025860 3090660 3155775 3221865) (quad 3288285 3355020 3422685 3490680)))) (n (n (n (quad 3558990 3628185 3697710 3767550) (quad 3838230 3909240 3980565 4052685)) (n (quad 4125135 4197900 4271415 4345260) (quad 4419420 4494285 4569480 4644990))) (n (n (quad 4721160 4797660 4874475 4951905) (quad 5029665 5107740 5186385 5265360)) (n (quad 5344650 5424465 5504610 5585070) (quad 5666010 5747280 5828865 5910885)))))) (n (n (n (n (n (quad 5993235 6075900 6158955 6242340) (quad 6326040 6410085 6494460 6579150)) (n (quad 6664141 6749419 6834970 6920781) (quad 7006839 7093131 7179645 7266369))) (n (n (quad 7353291 7440400 7527685 7615135) (quad 7702740 7790490 7878375 7966386)) (n (quad 8054514 8142750 8231086 8319514) (quad 8408026 8496615 8585274 8673996)))) (n (n (n (quad 8762775 8851605 8940480 9029395) (quad 9118345 9207325 9296331 9385359)) (n (quad 9474405 9563466 9652539 9741621) (quad 9830710 9919804 10008901 10098000))) (quadraticTree 4 10187100 89100 0))) (quadraticTree 6 11612700 89100 0))) (quadraticTree 8 17315100 89100 0)) (quadraticTree 9 40124700 89100 0))
def tailRank_88_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76635 83160))) (n (n (quad 90090 97440 105225 113460) (quad 122160 131340 141015 151200)) (n (quad 161910 173160 184965 197340) (quad 210300 223860 238035 252840))))) (n (n (n (n (quad 268290 284400 301185 318660) (quad 336840 355740 375375 395760)) (n (quad 416910 438840 461565 485100) (quad 509460 534660 560715 587640))) (n (n (quad 615450 644160 673785 704340) (quad 735840 768300 801735 836160)) (n (quad 871590 908040 945525 984060) (quad 1023660 1064340 1106115 1149000)))) (n (n (n (quad 1193010 1238160 1284465 1331940) (quad 1380600 1430460 1481535 1533840)) (n (quad 1587390 1642200 1698285 1755660) (quad 1814340 1874340 1935675 1998360))) (n (n (quad 2062410 2127840 2194665 2262900) (quad 2332560 2403660 2476215 2550240)) (n (quad 2625750 2702760 2781285 2861340) (quad 2942940 3026100 3110835 3197160)))))) (n (n (n (n (n (quad 3285090 3374640 3465825 3558660) (quad 3653160 3749340 3847215 3946800)) (n (quad 4048109 4151156 4255955 4362519) (quad 4470861 4580994 4692930 4806681))) (n (n (quad 4922259 5039675 5158940 5280065) (quad 5403060 5527935 5654700 5783364)) (n (quad 5913936 6046425 6180839 6317186) (quad 6455474 6595710 6737901 6882054)))) (n (n (n (quad 7028175 7176270 7326345 7478405) (quad 7632455 7788500 7946544 8106591)) (n (quad 8268645 8432709 8598786 8766879) (quad 8936990 9109121 9283274 9459450))) (quadraticTree 4 9637650 180225 2025))) (quadraticTree 6 12764250 212625 2025))) (quadraticTree 8 30454650 342225 2025)) (quadraticTree 9 184160250 860625 2025))
theorem rank_eq_88_44 : buildWUTables 88 44 = (baseRank_88_44, tailRank_88_44) := by decide +kernel
private theorem baseStats_88_44 : tailBase 88 44 = (89100, 5494500, 4529580, 366913800) := by decide +kernel
private theorem plateStats_88_44 : tailPlate 88 44 = (2025, 118470) := by decide +kernel
theorem groupStats_259_88_44 : statsWU 259 88 44 = (437400, 65924550, 24906420, 11710174050) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_260_88_44 : statsWU 260 88 44 = (439425, 66451050, 25024890, 11847064050) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_261_88_44 : statsWU 261 88 44 = (441450, 66979575, 25143360, 11985009075) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_262_88_44 : statsWU 262 88 44 = (443475, 67510125, 25261830, 12124013175) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_263_88_44 : statsWU 263 88 44 = (445500, 68042700, 25380300, 12264080400) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_264_88_44 : statsWU 264 88 44 = (447525, 68577300, 25498770, 12405214800) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_265_88_44 : statsWU 265 88 44 = (449550, 69113925, 25617240, 12547420425) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_266_88_44 : statsWU 266 88 44 = (451575, 69652575, 25735710, 12690701325) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_275_88_44 : statsWU 275 88 44 = (469800, 74591550, 26801940, 14029285050) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_276_88_44 : statsWU 276 88 44 = (471825, 75150450, 26920410, 14183541450) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_277_88_44 : statsWU 277 88 44 = (473850, 75711375, 27038880, 14338917675) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_280_88_44 : statsWU 280 88 44 = (479925, 77406300, 27394290, 14811805800) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_283_88_44 : statsWU 283 88 44 = (486000, 79119450, 27749700, 15294918150) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_284_88_44 : statsWU 284 88 44 = (488025, 79694550, 27868170, 15458246550) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_287_88_44 : statsWU 287 88 44 = (494100, 81432000, 28223580, 15955161300) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_288_88_44 : statsWU 288 88 44 = (496125, 82015200, 28342050, 16123122900) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_289_88_44 : statsWU 289 88 44 = (498150, 82600425, 28460520, 16292252925) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_290_88_44 : statsWU 290 88 44 = (500175, 83187675, 28578990, 16462555425) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_291_88_44 : statsWU 291 88 44 = (502200, 83776950, 28697460, 16634034450) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_292_88_44 : statsWU 292 88 44 = (504225, 84368250, 28815930, 16806694050) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_293_88_44 : statsWU 293 88 44 = (506250, 84961575, 28934400, 16980538275) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_294_88_44 : statsWU 294 88 44 = (508275, 85556925, 29052870, 17155571175) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_295_88_44 : statsWU 295 88 44 = (510300, 86154300, 29171340, 17331796800) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_296_88_44 : statsWU 296 88 44 = (512325, 86753700, 29289810, 17509219200) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)

end Koala7000.Anchor25QCert
