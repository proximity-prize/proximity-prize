import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_48_22 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 620 1261 1926) (quad 3204 4524 5887 7855)) (n (quad 9882 11969 14650 17404) (quad 20232 23640 27132 30709))) (n (n (quad 34849 39081 43406 48274) (quad 53239 58302 63885 69567)) (n (quad 75350 81628 88007 94488) (quad 101440 108492 115649 123249)))) (n (n (n (quad 130951 138757 146982 155307) (quad 163739 172562 181487 190518)) (n (quad 199916 209414 219021 228967) (quad 239015 249171 259642 270213))) (n (n (quad 280895 291864 302935 314116) (quad 325560 337104 348761 360653)) (n (quad 372647 384753 397070 409487) (quad 422019 434734 447551 460482))))) (n (n (n (n (quad 473572 486762 500069 513507) (quad 527047 540703 554466 568330)) (n (quad 582286 596349 610489 624721) (quad 639037 653430 667893 682419))) (n (n (quad 697002 711636 726315 741034) (quad 755788 770572 785382 800214)) (n (quad 815064 829929 844806 859692) (quad 874585 889483 904384 919287)))) (quadraticTree 5 934191 14904 0))) (quadraticTree 7 1411119 14904 0)) (quadraticTree 8 3318831 14904 0)) (quadraticTree 9 7134255 14904 0))
def tailRank_48_22 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6785 7872 9082 10424) (quad 11905 13535 15320 17271)))) (n (n (n (quad 19394 21699 24193 26886) (quad 29784 32898 36234 39802)) (n (quad 43609 47665 51976 56553) (quad 61402 66533 71953 77672))) (n (n (quad 83696 90036 96698 103692) (quad 111025 118707 126744 135147)) (n (quad 143922 153079 162625 172570) (quad 182920 193686 204874 216494))))) (n (n (n (n (quad 228553 241061 254024 267453) (quad 281354 295737 310609 325979)) (n (quad 341854 358243 375153 392592) (quad 410568 429088 448159 467788))) (n (n (quad 487981 508744 530083 552003) (quad 574509 597606 621298 645589)) (n (quad 670483 695983 722092 748813) (quad 776148 804099 832668 861856)))) (quadraticTree 5 891664 30429 621))) (quadraticTree 7 2173408 50301 621)) (quadraticTree 8 13659424 129789 621)) (quadraticTree 9 67154848 288765 621))
theorem rank_eq_48_22 : buildWUTables 48 22 = (baseRank_48_22, tailRank_48_22) := by
  decide +kernel
private theorem baseStats_48_22 : tailBase 48 22 = (14904, 496593, 408066, 17969463) := by decide +kernel
private theorem plateStats_48_22 : tailPlate 48 22 = (621, 19711) := by decide +kernel
theorem groupStats_182_48_22 : statsWU 182 48 22 = (98739, 10137618, 3069051, 1254004758) :=
  statsWU_of_cached (by decide) baseStats_48_22 plateStats_48_22 (by decide +kernel)
theorem groupStats_183_48_22 : statsWU 183 48 22 = (99360, 10251261, 3088762, 1274801427) :=
  statsWU_of_cached (by decide) baseStats_48_22 plateStats_48_22 (by decide +kernel)
theorem groupStats_184_48_22 : statsWU 184 48 22 = (99981, 10365525, 3108473, 1295826003) :=
  statsWU_of_cached (by decide) baseStats_48_22 plateStats_48_22 (by decide +kernel)
theorem groupStats_185_48_22 : statsWU 185 48 22 = (100602, 10480410, 3128184, 1317079728) :=
  statsWU_of_cached (by decide) baseStats_48_22 plateStats_48_22 (by decide +kernel)

def baseRank_49_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 649 1321 2016) (quad 3356 4739 6165 8229)) (n (quad 10353 12537 15349 18235) (quad 21195 24770 28430 32175))) (n (n (quad 36519 40956 45486 50596) (quad 55804 61110 66974 72938)) (n (quad 79002 85599 92296 99093) (quad 106398 113802 121307 129294)))) (n (n (n (quad 137380 145567 154211 162953) (quad 171797 181072 190445 199920)) (n (quad 209801 219779 229860 240321) (quad 250879 261540 272556 283668))) (n (n (quad 294884 306429 318070 329815) (quad 341864 354008 366257 378784)) (n (quad 391406 404133 417113 430187) (quad 443367 456774 470275 483882))))) (n (n (n (n (quad 497691 511593 525602 539787) (quad 554065 568450 582986 597614)) (n (quad 612350 627211 642164 657225) (quad 672386 687639 702976 718390))) (n (n (quad 733874 749421 765025 780680) (quad 796380 812120 827895 843700)) (n (quad 859531 875384 891255 907141) (quad 923039 938946 954860 970779)))) (n (n (n (quad 986701 1002625 1018550 1034475) (quad 1050400 1066325 1082250 1098175)) (n (quad 1114100 1130025 1145950 1161875) (quad 1177800 1193725 1209650 1225575))) (quadraticTree 4 1241500 15925 0)))) (quadraticTree 7 1496300 15925 0)) (quadraticTree 8 3534700 15925 0)) (quadraticTree 9 7611500 15925 0))
def tailRank_49_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9089 10437) (quad 11927 13568 15368 17336)))) (n (n (n (quad 19480 21809 24331 27055) (quad 29989 33142 36522 40138)) (n (quad 43998 48111 52485 57129) (quad 62051 67260 72764 78572))) (n (n (quad 84692 91133 97903 105011) (quad 112465 120274 128446 136990)) (n (quad 145914 155227 164937 175053) (quad 185583 196536 207920 219744))))) (n (n (n (n (quad 232016 244745 257939 271607) (quad 285757 300398 315538 331186)) (n (quad 347350 364039 381261 399025) (quad 417339 436211 455649 475660))) (n (n (quad 496251 517429 539200 561570) (quad 584545 608130 632330 657150)) (n (quad 682594 708666 735370 762709) (quad 790686 819304 848565 878471)))) (n (n (n (quad 909024 940225 972075 1004575) (quad 1037725 1071525 1105975 1141075)) (n (quad 1176825 1213225 1250275 1287975) (quad 1326325 1365325 1404975 1445275))) (quadraticTree 4 1486225 41600 650)))) (quadraticTree 7 2229825 52000 650)) (quadraticTree 8 14169025 135200 650)) (quadraticTree 9 69996225 301600 650))
theorem rank_eq_49_25 : buildWUTables 49 25 = (baseRank_49_25, tailRank_49_25) := by
  decide +kernel
private theorem baseStats_49_25 : tailBase 49 25 = (15925, 542100, 447200, 20033000) := by decide +kernel
private theorem plateStats_49_25 : tailPlate 49 25 = (650, 21125) := by decide +kernel
theorem groupStats_187_49_25 : statsWU 187 49 25 = (106275, 11203400, 3383575, 1423529900) :=
  statsWU_of_cached (by decide) baseStats_49_25 plateStats_49_25 (by decide +kernel)
theorem groupStats_188_49_25 : statsWU 188 49 25 = (106925, 11325600, 3404700, 1446503500) :=
  statsWU_of_cached (by decide) baseStats_49_25 plateStats_49_25 (by decide +kernel)
theorem groupStats_189_49_25 : statsWU 189 49 25 = (107575, 11448450, 3425825, 1469722150) :=
  statsWU_of_cached (by decide) baseStats_49_25 plateStats_49_25 (by decide +kernel)
theorem groupStats_190_49_25 : statsWU 190 49 25 = (108225, 11571950, 3446950, 1493187150) :=
  statsWU_of_cached (by decide) baseStats_49_25 plateStats_49_25 (by decide +kernel)

def baseRank_67_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1177 2383 3624) (quad 6032 8501 11032 14722)) (n (quad 18498 22364 27375 32497) (quad 37732 44097 50594 57225))) (n (n (quad 64968 72861 80906 90042) (quad 99343 108811 119346 130058)) (n (quad 140949 152880 164997 177302) (quad 190617 204124 217825 232503)))) (n (n (n (quad 247377 262449 278465 294679) (quad 311096 328421 345948 363679)) (n (quad 382285 401092 420108 439960) (quad 460017 480281 501348 522617))) (n (n (quad 544098 566342 588792 611452) (quad 634842 658435 682243 706741)) (n (quad 731446 756364 781939 807718) (quad 833715 860329 887151 914189))))) (n (n (n (n (quad 941811 969638 997686 1026278) (quad 1055079 1084099 1113630 1143367)) (n (quad 1173328 1203760 1234402 1265266) (quad 1296568 1328077 1359813 1391947))) (n (n (quad 1424292 1456862 1489797 1522940) (quad 1556313 1590011 1623921 1658059)) (n (quad 1692489 1727128 1762000 1797124) (quad 1832461 1868029 1903816 1939814)))) (n (n (n (quad 1976010 2012424 2049016 2085805) (quad 2122780 2159932 2197249 2234752)) (n (quad 2272400 2310213 2348181 2386294) (quad 2424542 2462916 2501407 2540006))) (n (n (quad 2578705 2617496 2656371 2695323) (quad 2734345 2773430 2812572 2851765)) (n (quad 2891003 2930281 2969594 3008937) (quad 3048306 3087697 3127106 3166530)))))) (n (n (n (n (n (quad 3205966 3245411 3284863 3324320) (quad 3363780 3403242 3442705 3482168)) (n (quad 3521631 3561094 3600557 3640020) (quad 3679483 3718946 3758409 3797872))) (quadraticTree 4 3837335 39463 0)) (quadraticTree 5 4468743 39463 0)) (quadraticTree 6 5731559 39463 0))) (quadraticTree 8 8257191 39463 0)) (quadraticTree 9 18359719 39463 0))
def tailRank_67_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19568 21942 24523 27323) (quad 30351 33620 37139 40921)) (n (quad 44975 49315 53949 58892) (quad 64152 69744 75676 81963))) (n (n (quad 88613 95641 103055 110870) (quad 119094 127742 136822 146349)) (n (quad 156331 166783 177713 189136) (quad 201060 213500 226464 239967))))) (n (n (n (n (quad 254017 268629 283811 299578) (quad 315938 332906 350490 368705)) (n (quad 387559 407067 427237 448084) (quad 469616 491848 514788 538451))) (n (n (quad 562845 587985 613879 640542) (quad 667982 696214 725246 755093)) (n (quad 785763 817271 849625 882840) (quad 916924 951892 987752 1024518)))) (n (n (n (quad 1062199 1100808 1140354 1180850) (quad 1222305 1264731 1308138 1352537)) (n (quad 1397938 1444352 1491789 1540259) (quad 1589772 1640337 1691963 1744659))) (n (n (quad 1798433 1853293 1909247 1966302) (quad 2024465 2083743 2144142 2205668)) (n (quad 2268327 2332124 2397064 2463152) (quad 2530392 2598788 2668344 2739063)))))) (n (n (n (n (n (quad 2810948 2884002 2958227 3033625) (quad 3110198 3187947 3266873 3346977)) (n (quad 3428259 3510719 3594357 3679173) (quad 3765167 3852339 3940689 4030217))) (quadraticTree 4 4120923 91884 1178)) (quadraticTree 5 5732427 110732 1178)) (quadraticTree 6 9860139 148428 1178))) (quadraticTree 8 21734379 223820 1178)) (quadraticTree 9 117482219 525388 1178))
theorem rank_eq_67_30 : buildWUTables 67 30 = (baseRank_67_30, tailRank_67_30) := by
  decide +kernel
private theorem baseStats_67_30 : tailBase 67 30 = (39463, 1845337, 1511901, 93576197) := by decide +kernel
private theorem plateStats_67_30 : tailPlate 67 30 = (1178, 52173) := by decide +kernel
theorem groupStats_143_67_30 : statsWU 143 67 30 = (130169, 11369467, 5529222, 1138418611) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_144_67_30 : statsWU 144 67 30 = (131347, 11539099, 5581395, 1162845619) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_145_67_30 : statsWU 145 67 30 = (132525, 11709909, 5633568, 1187613069) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_146_67_30 : statsWU 146 67 30 = (133703, 11881897, 5685741, 1212723317) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_147_67_30 : statsWU 147 67 30 = (134881, 12055063, 5737914, 1238178719) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_148_67_30 : statsWU 148 67 30 = (136059, 12229407, 5790087, 1263981631) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_149_67_30 : statsWU 149 67 30 = (137237, 12404929, 5842260, 1290134409) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_150_67_30 : statsWU 150 67 30 = (138415, 12581629, 5894433, 1316639409) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_151_67_30 : statsWU 151 67 30 = (139593, 12759507, 5946606, 1343498987) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_152_67_30 : statsWU 152 67 30 = (140771, 12938563, 5998779, 1370715499) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_153_67_30 : statsWU 153 67 30 = (141949, 13118797, 6050952, 1398291301) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_154_67_30 : statsWU 154 67 30 = (143127, 13300209, 6103125, 1426228749) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_155_67_30 : statsWU 155 67 30 = (144305, 13482799, 6155298, 1454530199) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_156_67_30 : statsWU 156 67 30 = (145483, 13666567, 6207471, 1483198007) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_157_67_30 : statsWU 157 67 30 = (146661, 13851513, 6259644, 1512234529) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_158_67_30 : statsWU 158 67 30 = (147839, 14037637, 6311817, 1541642121) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_159_67_30 : statsWU 159 67 30 = (149017, 14224939, 6363990, 1571423139) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_160_67_30 : statsWU 160 67 30 = (150195, 14413419, 6416163, 1601579939) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_161_67_30 : statsWU 161 67 30 = (151373, 14603077, 6468336, 1632114877) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_162_67_30 : statsWU 162 67 30 = (152551, 14793913, 6520509, 1663030309) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_163_67_30 : statsWU 163 67 30 = (153729, 14985927, 6572682, 1694328591) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_164_67_30 : statsWU 164 67 30 = (154907, 15179119, 6624855, 1726012079) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_165_67_30 : statsWU 165 67 30 = (156085, 15373489, 6677028, 1758083129) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_166_67_30 : statsWU 166 67 30 = (157263, 15569037, 6729201, 1790544097) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_167_67_30 : statsWU 167 67 30 = (158441, 15765763, 6781374, 1823397339) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_168_67_30 : statsWU 168 67 30 = (159619, 15963667, 6833547, 1856645211) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_169_67_30 : statsWU 169 67 30 = (160797, 16162749, 6885720, 1890290069) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_170_67_30 : statsWU 170 67 30 = (161975, 16363009, 6937893, 1924334269) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_171_67_30 : statsWU 171 67 30 = (163153, 16564447, 6990066, 1958780167) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_172_67_30 : statsWU 172 67 30 = (164331, 16767063, 7042239, 1993630119) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_173_67_30 : statsWU 173 67 30 = (165509, 16970857, 7094412, 2028886481) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_174_67_30 : statsWU 174 67 30 = (166687, 17175829, 7146585, 2064551609) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_175_67_30 : statsWU 175 67 30 = (167865, 17381979, 7198758, 2100627859) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_176_67_30 : statsWU 176 67 30 = (169043, 17589307, 7250931, 2137117587) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_177_67_30 : statsWU 177 67 30 = (170221, 17797813, 7303104, 2174023149) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_178_67_30 : statsWU 178 67 30 = (171399, 18007497, 7355277, 2211346901) :=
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
theorem groupStats_190_67_30 : statsWU 190 67 30 = (185535, 20615589, 7981353, 2692708329) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_249_67_30 : statsWU 249 67 30 = (255037, 35906029, 11059560, 6076760709) :=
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
theorem groupStats_257_67_30 : statsWU 257 67 30 = (264461, 38295013, 11476944, 6682417629) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_258_67_30 : statsWU 258 67 30 = (265639, 38598937, 11529117, 6760830021) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_259_67_30 : statsWU 259 67 30 = (266817, 38904039, 11581290, 6839851439) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_260_67_30 : statsWU 260 67 30 = (267995, 39210319, 11633463, 6919484239) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_261_67_30 : statsWU 261 67 30 = (269173, 39517777, 11685636, 6999730777) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_262_67_30 : statsWU 262 67 30 = (270351, 39826413, 11737809, 7080593409) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_263_67_30 : statsWU 263 67 30 = (271529, 40136227, 11789982, 7162074491) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)

def baseRank_68_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1223 2478 3766) (quad 6272 8840 11471 15312)) (n (quad 19242 23262 28481 33813) (quad 39259 45890 52655 59555))) (n (n (quad 67623 75843 84216 93737) (quad 103425 113281 124262 135422)) (n (quad 146762 159201 171828 184644) (quad 198530 212610 226885 242198)))) (n (n (n (quad 257708 273416 290127 307036) (quad 324144 342220 360493 378967)) (n (quad 398372 417975 437779 458479) (quad 479376 500476 522435 544592))) (n (n (quad 566952 590136 613517 637103) (quad 661476 686047 710823 736351)) (n (quad 762076 788008 814655 841500) (quad 868552 896284 924213 952351))))) (n (n (n (n (quad 981132 1010111 1039299 1069095) (quad 1099088 1129292 1160067 1191040)) (n (quad 1222224 1253944 1285861 1317991) (quad 1350620 1383447 1416487 1449991))) (n (n (quad 1483692 1517608 1551951 1586492) (quad 1621248 1656396 1691741 1727303)) (n (quad 1763220 1799335 1835667 1872319) (quad 1909168 1946236 1983587 2021136)))) (n (n (n (quad 2058904 2096920 2135133 2173567) (quad 2212212 2251055 2290119 2329359)) (n (quad 2368797 2408422 2448223 2488189) (quad 2528310 2568576 2608977 2649504))) (n (n (quad 2690148 2730900 2771752 2812696) (quad 2853724 2894829 2936004 2977242)) (n (quad 3018537 3059883 3101274 3142705) (quad 3184171 3225667 3267189 3308733)))))) (n (n (n (n (n (quad 3350295 3391872 3433461 3475059) (quad 3516664 3558274 3599887 3641502)) (n (quad 3683118 3724734 3766350 3807966) (quad 3849582 3891198 3932814 3974430))) (quadraticTree 4 4016046 41616 0)) (quadraticTree 5 4681902 41616 0)) (quadraticTree 6 6013614 41616 0))) (quadraticTree 8 8677038 41616 0)) (quadraticTree 9 19330734 41616 0))
def tailRank_68_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27338) (quad 30378 33662 37203 41011)) (n (quad 45099 49478 54160 59156) (quad 64479 70139 76149 82520))) (n (n (quad 89264 96392 103917 111849) (quad 120201 128984 138210 147890)) (n (quad 158037 168661 179775 191390) (quad 203518 216170 229359 243095))))) (n (n (n (n (quad 257391 272258 287708 303752) (quad 320403 337671 355569 374108)) (n (quad 393300 413156 433689 454909) (quad 476829 499460 522814 546902))) (n (n (quad 571737 597329 623691 650834) (quad 678770 707510 737067 767451)) (n (quad 798675 830750 863688 897500) (quad 932199 967795 1004301 1041728)))) (n (n (n (quad 1080088 1119392 1159653 1200881) (quad 1243089 1286288 1330490 1375706)) (n (quad 1421948 1469227 1517554 1566940) (quad 1617395 1668929 1721552 1775273))) (n (n (quad 1830101 1886045 1943113 2001313) (quad 2060653 2121140 2182781 2245583)) (n (quad 2309552 2374694 2441015 2508520) (quad 2577214 2647102 2718188 2790476)))))) (n (n (n (n (n (quad 2863970 2938673 3014588 3091718) (quad 3170065 3249631 3330418 3412427)) (n (quad 3495659 3580115 3665795 3752699) (quad 3840827 3930179 4020755 4112555))) (quadraticTree 4 4205579 94248 1224)) (quadraticTree 5 5860427 113832 1224)) (quadraticTree 6 10110155 153000 1224))) (quadraticTree 8 22369739 231336 1224)) (quadraticTree 9 121543115 544680 1224))
theorem rank_eq_68_33 : buildWUTables 68 33 = (baseRank_68_33, tailRank_68_33) := by
  decide +kernel
private theorem baseStats_68_33 : tailBase 68 33 = (41616, 1976658, 1629178, 101765094) := by decide +kernel
private theorem plateStats_68_33 : tailPlate 68 33 = (1224, 55267) := by decide +kernel
theorem groupStats_242_68_33 : statsWU 242 68 33 = (255816, 35177658, 11300903, 5794558494) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_243_68_33 : statsWU 243 68 33 = (257040, 35475090, 11356170, 5866834470) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_244_68_33 : statsWU 244 68 33 = (258264, 35773746, 11411437, 5939706534) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_245_68_33 : statsWU 245 68 33 = (259488, 36073626, 11466704, 6013177134) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_248_68_33 : statsWU 248 68 33 = (263160, 36980610, 11632505, 6237204630) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_250_68_33 : statsWU 250 68 33 = (265608, 37591386, 11743039, 6389593854) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_251_68_33 : statsWU 251 68 33 = (266832, 37898610, 11798306, 6466707078) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_258_68_33 : statsWU 258 68 33 = (275400, 40083450, 12185175, 7023875550) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_259_68_33 : statsWU 259 68 33 = (276624, 40400466, 12240442, 7105982694) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_266_68_33 : statsWU 266 68 33 = (285192, 42653850, 12627311, 7698656958) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)

def baseRank_69_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1259 2551 3876) (quad 6456 9099 11805 15759)) (n (quad 19803 23937 29309 34795) (quad 40395 47220 54180 61275))) (n (n (quad 69579 78036 86646 96446) (quad 106414 116550 127854 139338)) (n (quad 151002 163809 176805 189990) (quad 204290 218785 233475 249249)))) (n (n (n (quad 265221 281391 298611 316029) (quad 333646 352277 371106 390134)) (n (quad 410141 430345 450749 472096) (quad 493640 515384 538036 560884))) (n (n (quad 583933 607854 631971 656289) (quad 681444 706794 732346 758699)) (n (quad 785247 811997 839513 867223) (quad 895136 923779 952616 981656))))) (n (n (n (n (quad 1011391 1041319 1071451 1102242) (quad 1133226 1164414 1196226 1228230)) (n (quad 1260439 1293236 1326225 1359419) (quad 1393166 1427104 1461248 1495909))) (n (n (quad 1530761 1565819 1601359 1637089) (quad 1673026 1709409 1745982 1782762)) (n (quad 1819953 1857333 1894921 1932884) (quad 1971036 2009396 2048096 2086984)))) (n (n (n (quad 2126081 2165482 2205071 2244869) (quad 2284936 2325190 2365654 2406351)) (n (quad 2447235 2488329 2529621 2571100) (quad 2612755 2654575 2696550 2738670))) (n (n (quad 2780925 2823306 2865804 2908410) (quad 2951116 2993914 3036796 3079755)) (n (quad 3122784 3165876 3209025 3252225) (quad 3295470 3338755 3382075 3425425)))))) (n (n (n (n (n (quad 3468801 3512199 3555615 3599046) (quad 3642489 3685941 3729400 3772864)) (n (quad 3816331 3859800 3903270 3946740) (quad 3990210 4033680 4077150 4120620))) (quadraticTree 4 4164090 43470 0)) (quadraticTree 5 4859610 43470 0)) (quadraticTree 6 6250650 43470 0))) (quadraticTree 8 9032730 43470 0)) (quadraticTree 9 20161050 43470 0))
def tailRank_69_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30380 33667 37211 41024)) (n (quad 45118 49505 54196 59204) (quad 64540 70216 76244 82636))) (n (n (quad 89403 96558 104112 112077) (quad 120465 129288 138557 148285)) (n (quad 158483 169163 180337 192017) (quad 204214 216941 230209 244030))))) (n (n (n (n (quad 258416 273379 288930 305082) (quad 321846 339234 357258 375930)) (n (quad 395261 415264 435950 457331) (quad 479419 502226 525763 550043))) (n (n (quad 575077 600877 627455 654823) (quad 682992 711975 741783 772428)) (n (quad 803922 836277 869504 903616) (quad 938624 974540 1011376 1049144)))) (n (n (n (quad 1087855 1127522 1168156 1209769) (quad 1252373 1295980 1340601 1386249)) (n (quad 1432935 1480671 1529469 1579340) (quad 1630295 1682345 1735500 1789770))) (n (n (quad 1845165 1901694 1959366 2018190) (quad 2078174 2139326 2201654 2265165)) (n (quad 2329866 2395764 2462865 2531175) (quad 2600700 2671445 2743415 2816615)))))) (n (n (n (n (n (quad 2891049 2966721 3043635 3121794) (quad 3201201 3281859 3363770 3446936)) (n (quad 3531359 3617040 3703980 3792180) (quad 3881640 3972360 4064340 4157580))) (quadraticTree 4 4252080 95760 1260)) (quadraticTree 5 5935440 115920 1260)) (quadraticTree 6 10269840 156240 1260))) (quadraticTree 8 22809360 236880 1260)) (quadraticTree 9 124577040 559440 1260))
theorem rank_eq_69_36 : buildWUTables 69 36 = (baseRank_69_36, tailRank_69_36) := by
  decide +kernel
private theorem baseStats_69_36 : tailBase 69 36 = (43470, 2095590, 1727880, 109491900) := by decide +kernel
private theorem plateStats_69_36 : tailPlate 69 36 = (1260, 57750) := by decide +kernel
theorem groupStats_249_69_36 : statsWU 249 69 36 = (271530, 38357130, 12180630, 6497680560) :=
  statsWU_of_cached (by decide) baseStats_69_36 plateStats_69_36 (by decide +kernel)
theorem groupStats_252_69_36 : statsWU 252 69 36 = (275310, 39305910, 12353880, 6735826860) :=
  statsWU_of_cached (by decide) baseStats_69_36 plateStats_69_36 (by decide +kernel)
theorem groupStats_253_69_36 : statsWU 253 69 36 = (276570, 39624690, 12411630, 6816478200) :=
  statsWU_of_cached (by decide) baseStats_69_36 plateStats_69_36 (by decide +kernel)
theorem groupStats_254_69_36 : statsWU 254 69 36 = (277830, 39944730, 12469380, 6897768360) :=
  statsWU_of_cached (by decide) baseStats_69_36 plateStats_69_36 (by decide +kernel)
theorem groupStats_255_69_36 : statsWU 255 69 36 = (279090, 40266030, 12527130, 6979699860) :=
  statsWU_of_cached (by decide) baseStats_69_36 plateStats_69_36 (by decide +kernel)
theorem groupStats_257_69_36 : statsWU 257 69 36 = (281610, 40912410, 12642630, 7145496960) :=
  statsWU_of_cached (by decide) baseStats_69_36 plateStats_69_36 (by decide +kernel)

def baseRank_87_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1973 3986 6043) (quad 10065 14168 18353 24495)) (n (quad 30754 37132 45455 53929) (quad 62556 73113 83852 94775))) (n (n (quad 107610 120655 133912 149060) (quad 164443 180063 197550 215294)) (n (quad 233297 253140 273259 293656) (quad 315863 338362 361155 385725)))) (n (n (n (quad 410600 435782 462705 489943) (quad 517498 546755 576334 606237)) (n (quad 637800 669689 701906 735739) (quad 769900 804393 840456 876850))) (n (n (quad 913577 951830 990413 1029333) (quad 1069730 1110460 1151526 1194025)) (n (quad 1236855 1280025 1324579 1369467) (quad 1414694 1461261 1508160 1555402))))) (n (n (n (n (quad 1603935 1652803 1702013 1752470) (quad 1803260 1854396 1906730 1959400)) (n (quad 2012415 2066584 2121087 2175939) (quad 2231896 2288190 2344832 2402535))) (n (n (quad 2460573 2518963 2578365 2638105) (quad 2698196 2759255 2820650 2882400)) (n (quad 2945069 3008077 3071439 3135676) (quad 3200250 3265182 3330940 3397038)))) (n (n (n (quad 3463493 3530730 3598305 3666241) (quad 3734910 3803920 3873290 3943349)) (n (quad 4013747 4084509 4155911 4227655) (quad 4299762 4372465 4445508 4518918))) (n (n (quad 4592875 4667175 4741841 4817010) (quad 4892520 4968400 5044734 5121412)) (n (quad 5198459 5275916 5353715 5431887) (quad 5510420 5589298 5668548 5748115)))))) (n (n (n (n (n (quad 5828026 5908266 5988822 6069679) (quad 6150865 6232324 6314084 6396131)) (n (quad 6478451 6561031 6643858 6726919) (quad 6810202 6893695 6977386 7061264))) (n (n (quad 7145318 7229537 7313911 7398430) (quad 7483084 7567864 7652761 7737766)) (n (quad 7822871 7908068 7993349 8078707) (quad 8164135 8249626 8335174 8420773)))) (n (n (n (quad 8506417 8592101 8677820 8763569) (quad 8849344 8935141 9020956 9106786)) (n (quad 9192628 9278479 9364337 9450200) (quad 9536066 9621934 9707803 9793672))) (quadraticTree 4 9879541 85869 0))) (quadraticTree 6 11253445 85869 0))) (quadraticTree 8 16749061 85869 0)) (quadraticTree 9 38731525 85869 0))
def tailRank_87_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64737 70492 76620 83134))) (n (n (quad 90050 97381 105144 113351) (quad 122020 131163 140797 150935)) (n (quad 161594 172786 184529 196835) (quad 209721 223200 237289 252000))))) (n (n (n (n (quad 267351 283354 300026 317380) (quad 335433 354197 373690 393924)) (n (quad 414916 436679 459230 482581) (quad 506750 531749 557595 584301))) (n (n (quad 611884 640356 669735 700033) (quad 731267 763450 796599 830726)) (n (quad 865849 901980 939136 977330) (quad 1016579 1056895 1098296 1140794)))) (n (n (n (quad 1184406 1229145 1275028 1322067) (quad 1370280 1419679 1470281 1522099)) (n (quad 1575150 1629446 1685005 1741839) (quad 1799965 1859396 1920149 1982236))) (n (n (quad 2045675 2110478 2176662 2244240) (quad 2313229 2383641 2455494 2528800)) (n (quad 2603576 2679835 2757594 2836865) (quad 2917666 3000009 3083911 3169385)))))) (n (n (n (n (n (quad 3256447 3345110 3435390 3527300) (quad 3620855 3716069 3812956 3911530)) (n (quad 4011805 4113794 4217510 4322966) (quad 4430174 4539146 4649894 4762429))) (n (n (quad 4876762 4992904 5110865 5230655) (quad 5352284 5475761 5601095 5728295)) (n (quad 5857369 5988325 6121171 6255914) (quad 6392561 6531119 6671594 6813992)))) (n (n (n (quad 6958319 7104580 7252780 7402924) (quad 7555016 7709060 7865060 8023019)) (n (quad 8182940 8344826 8508679 8674501) (quad 8842294 9012059 9183797 9357509))) (quadraticTree 4 9533195 177660 1974))) (quadraticTree 6 12612635 209244 1974))) (quadraticTree 8 29983835 335580 1974)) (quadraticTree 9 180323675 840924 1974))
theorem rank_eq_87_41 : buildWUTables 87 41 = (baseRank_87_41, tailRank_87_41) := by
  decide +kernel
private theorem baseStats_87_41 : tailBase 87 41 = (85869, 5233403, 4305553, 345455593) := by decide +kernel
private theorem plateStats_87_41 : tailPlate 87 41 = (1974, 113995) := by decide +kernel
theorem groupStats_260_87_41 : statsWU 260 87 41 = (429345, 64826489, 24140683, 11551417339) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_261_87_41 : statsWU 261 87 41 = (431319, 65341703, 24254678, 11685888193) :=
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
theorem groupStats_289_87_41 : statsWU 289 87 41 = (486591, 80569139, 27446538, 15884653309) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)

def baseRank_88_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2024 4091 6200) (quad 10329 14541 18834 25140)) (n (quad 31566 38109 46655 55355) (quad 64205 75045 86070 97275))) (n (n (quad 110454 123846 137445 152999) (quad 168791 184814 202770 220986)) (n (quad 239454 259830 280485 301410) (quad 324215 347315 370700 395934)))) (n (n (n (quad 421476 447315 474969 502941) (quad 531219 561275 591656 622349)) (n (quad 654780 687540 720615 755385) (quad 790485 825900 862965 900360))) (n (n (quad 938070 977385 1017030 1056990) (quad 1098510 1140360 1182525 1226205)) (n (quad 1270215 1314540 1360335 1406460) (quad 1452900 1500765 1548960 1597470))))) (n (n (n (n (quad 1647360 1697580 1748115 1799985) (quad 1852185 1904700 1958505 2012640)) (n (quad 2067090 2122785 2178810 2235150) (quad 2292690 2350560 2408745 2468085))) (n (n (quad 2527755 2587740 2648835 2710260) (quad 2772000 2834805 2897940 2961390)) (n (quad 3025860 3090660 3155775 3221865) (quad 3288285 3355020 3422685 3490680)))) (n (n (n (quad 3558990 3628185 3697710 3767550) (quad 3838230 3909240 3980565 4052685)) (n (quad 4125135 4197900 4271415 4345260) (quad 4419420 4494285 4569480 4644990))) (n (n (quad 4721160 4797660 4874475 4951905) (quad 5029665 5107740 5186385 5265360)) (n (quad 5344650 5424465 5504610 5585070) (quad 5666010 5747280 5828865 5910885)))))) (n (n (n (n (n (quad 5993235 6075900 6158955 6242340) (quad 6326040 6410085 6494460 6579150)) (n (quad 6664141 6749419 6834970 6920781) (quad 7006839 7093131 7179645 7266369))) (n (n (quad 7353291 7440400 7527685 7615135) (quad 7702740 7790490 7878375 7966386)) (n (quad 8054514 8142750 8231086 8319514) (quad 8408026 8496615 8585274 8673996)))) (n (n (n (quad 8762775 8851605 8940480 9029395) (quad 9118345 9207325 9296331 9385359)) (n (quad 9474405 9563466 9652539 9741621) (quad 9830710 9919804 10008901 10098000))) (quadraticTree 4 10187100 89100 0))) (quadraticTree 6 11612700 89100 0))) (quadraticTree 8 17315100 89100 0)) (quadraticTree 9 40124700 89100 0))
def tailRank_88_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76635 83160))) (n (n (quad 90090 97440 105225 113460) (quad 122160 131340 141015 151200)) (n (quad 161910 173160 184965 197340) (quad 210300 223860 238035 252840))))) (n (n (n (n (quad 268290 284400 301185 318660) (quad 336840 355740 375375 395760)) (n (quad 416910 438840 461565 485100) (quad 509460 534660 560715 587640))) (n (n (quad 615450 644160 673785 704340) (quad 735840 768300 801735 836160)) (n (quad 871590 908040 945525 984060) (quad 1023660 1064340 1106115 1149000)))) (n (n (n (quad 1193010 1238160 1284465 1331940) (quad 1380600 1430460 1481535 1533840)) (n (quad 1587390 1642200 1698285 1755660) (quad 1814340 1874340 1935675 1998360))) (n (n (quad 2062410 2127840 2194665 2262900) (quad 2332560 2403660 2476215 2550240)) (n (quad 2625750 2702760 2781285 2861340) (quad 2942940 3026100 3110835 3197160)))))) (n (n (n (n (n (quad 3285090 3374640 3465825 3558660) (quad 3653160 3749340 3847215 3946800)) (n (quad 4048109 4151156 4255955 4362519) (quad 4470861 4580994 4692930 4806681))) (n (n (quad 4922259 5039675 5158940 5280065) (quad 5403060 5527935 5654700 5783364)) (n (quad 5913936 6046425 6180839 6317186) (quad 6455474 6595710 6737901 6882054)))) (n (n (n (quad 7028175 7176270 7326345 7478405) (quad 7632455 7788500 7946544 8106591)) (n (quad 8268645 8432709 8598786 8766879) (quad 8936990 9109121 9283274 9459450))) (quadraticTree 4 9637650 180225 2025))) (quadraticTree 6 12764250 212625 2025))) (quadraticTree 8 30454650 342225 2025)) (quadraticTree 9 184160250 860625 2025))
theorem rank_eq_88_44 : buildWUTables 88 44 = (baseRank_88_44, tailRank_88_44) := by
  decide +kernel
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
theorem groupStats_267_88_44 : statsWU 267 88 44 = (453600, 70193250, 25854180, 12835061550) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_268_88_44 : statsWU 268 88 44 = (455625, 70735950, 25972650, 12980505150) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_269_88_44 : statsWU 269 88 44 = (457650, 71280675, 26091120, 13127036175) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_270_88_44 : statsWU 270 88 44 = (459675, 71827425, 26209590, 13274658675) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_271_88_44 : statsWU 271 88 44 = (461700, 72376200, 26328060, 13423376700) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_272_88_44 : statsWU 272 88 44 = (463725, 72927000, 26446530, 13573194300) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_273_88_44 : statsWU 273 88 44 = (465750, 73479825, 26565000, 13724115525) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_274_88_44 : statsWU 274 88 44 = (467775, 74034675, 26683470, 13876144425) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_275_88_44 : statsWU 275 88 44 = (469800, 74591550, 26801940, 14029285050) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_276_88_44 : statsWU 276 88 44 = (471825, 75150450, 26920410, 14183541450) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_277_88_44 : statsWU 277 88 44 = (473850, 75711375, 27038880, 14338917675) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_278_88_44 : statsWU 278 88 44 = (475875, 76274325, 27157350, 14495417775) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_279_88_44 : statsWU 279 88 44 = (477900, 76839300, 27275820, 14653045800) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_280_88_44 : statsWU 280 88 44 = (479925, 77406300, 27394290, 14811805800) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_281_88_44 : statsWU 281 88 44 = (481950, 77975325, 27512760, 14971701825) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_282_88_44 : statsWU 282 88 44 = (483975, 78546375, 27631230, 15132737925) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_283_88_44 : statsWU 283 88 44 = (486000, 79119450, 27749700, 15294918150) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_284_88_44 : statsWU 284 88 44 = (488025, 79694550, 27868170, 15458246550) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_285_88_44 : statsWU 285 88 44 = (490050, 80271675, 27986640, 15622727175) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_286_88_44 : statsWU 286 88 44 = (492075, 80850825, 28105110, 15788364075) :=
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
theorem groupStats_296_88_44 : statsWU 296 88 44 = (512325, 86753700, 29289810, 17509219200) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_316_88_44 : statsWU 316 88 44 = (552825, 99166950, 31659210, 21315226950) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_317_88_44 : statsWU 317 88 44 = (554850, 99808875, 31777680, 21518717175) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_318_88_44 : statsWU 318 88 44 = (556875, 100452825, 31896150, 21723493275) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_319_88_44 : statsWU 319 88 44 = (558900, 101098800, 32014620, 21929559300) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_320_88_44 : statsWU 320 88 44 = (560925, 101746800, 32133090, 22136919300) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)

def baseRank_106_49 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2899 5846 8848) (quad 14738 20728 26819 35790)) (n (quad 44905 54169 66298 78616) (quad 91125 106484 122072 137892))) (n (n (quad 156543 175461 194649 216646) (quad 238945 261549 286937 312659)) (n (quad 338718 367533 396711 426255) (quad 458524 491182 524232 559973)))) (n (n (n (quad 596126 632694 671916 711570) (quad 751659 794362 837514 881118)) (n (quad 927293 973931 1021035 1070664) (quad 1120767 1171347 1224403 1277941))) (n (n (quad 1331964 1388411 1445345 1502770) (quad 1562565 1622852 1683634 1746733)) (n (quad 1810326 1874420 1940774 2007627) (quad 2074982 2144544 2214604 2285172))))) (n (n (n (n (quad 2357887 2431105 2504829 2580647) (quad 2656965 2733795 2812658 2892026)) (n (quad 2971904 3053762 3136122 3218998) (quad 3303793 3389095 3474911 3562593))) (n (n (quad 3650779 3739485 3829996 3921016) (quad 4012554 4105844 4199640 4293960)) (n (quad 4389971 4486493 4583537 4682219) (quad 4781409 4881127 4982422 5084230)))) (n (n (n (quad 5186564 5290422 5394790 5499690) (quad 5606053 5712931 5820339 5929157)) (n (quad 6038487 6148353 6259568 6371300) (quad 6483566 6597128 6711204 6825820))) (n (n (quad 6941671 7058041 7174949 7293039) (quad 7411645 7530795 7651066 7771858)) (n (quad 7893192 8015594 8138514 8261982) (quad 8386457 8511455 8636999 8763497)))))) (n (n (n (n (n (quad 8890515 9018085 9146548 9275536) (quad 9405074 9535452 9666352 9797808)) (n (quad 9930043 10062805 10196121 10330163) (quad 10464729 10599855 10735646 10871966))) (n (n (quad 11008844 11146334 11284350 11422930) (quad 11562061 11701723 11841947 11982669)) (n (quad 12123920 12265681 12407938 12550672) (quad 12693915 12837602 12981765 13126386)))) (n (n (n (quad 13271450 13416939 13562886 13709225) (quad 13855989 14003161 14150725 14298665)) (n (quad 14446965 14595610 14744585 14893875) (quad 15043466 15193344 15343495 15493906))) (n (n (quad 15644564 15795456 15946570 16097894) (quad 16249416 16401125 16553010 16705060)) (n (quad 16857265 17009615 17162100 17314711) (quad 17467439 17620275 17773211 17926239))))) (n (n (n (n (quad 18079351 18232540 18385799 18539121) (quad 18692500 18845930 18999405 19152920)) (n (quad 19306470 19460050 19613656 19767284) (quad 19920930 20074591 20228264 20381946))) (n (n (quad 20535635 20689329 20843026 20996725) (quad 21150425 21304125 21457825 21611525)) (n (quad 21765225 21918925 22072625 22226325) (quad 22380025 22533725 22687425 22841125)))) (quadraticTree 5 22994825 153700 0)))) (quadraticTree 8 27913225 153700 0)) (quadraticTree 9 67260425 153700 0))
def tailRank_106_49 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113525) (quad 122262 131491 141230 151495)) (n (quad 162305 173675 185625 198170) (quad 211330 225120 239561 254667))))) (n (n (n (n (quad 270460 286954 304171 322125) (quad 340838 360324 380605 401695)) (n (quad 423616 446382 470015 494529) (quad 519946 546280 573553 601779))) (n (n (quad 630980 661170 692371 724597) (quad 757870 792204 827621 864135)) (n (quad 901768 940534 980455 1021545) (quad 1063826 1107312 1152025 1197979)))) (n (n (n (quad 1245196 1293690 1343483 1394589) (quad 1447030 1500820 1555981 1612527)) (n (quad 1670480 1729854 1790671 1852945) (quad 1916698 1981944 2048705 2116995))) (n (n (quad 2186836 2258242 2331235 2405829) (quad 2482046 2559900 2639413 2720599)) (n (quad 2803480 2888070 2974391 3062457) (quad 3152290 3243904 3337321 3432555)))))) (n (n (n (n (n (quad 3529628 3628554 3729355 3832045) (quad 3936646 4043172 4151645 4262079)) (n (quad 4374496 4488910 4605343 4723809) (quad 4844330 4966920 5091601 5218387))) (n (n (quad 5347300 5478354 5611571 5746965) (quad 5884558 6024364 6166405 6310695)) (n (quad 6457255 6606100 6757250 6910720) (quad 7066530 7224695 7385234 7548163)))) (n (n (n (quad 7713500 7881261 8051464 8224125) (quad 8399261 8576889 8757025 8939685)) (n (quad 9124885 9312640 9502965 9695875) (quad 9891384 10089506 10290255 10493644))) (n (n (quad 10699686 10908394 11119780 11333856) (quad 11550634 11770125 11992340 12217290)) (n (quad 12444985 12675435 12908650 13144639) (quad 13383411 13624975 13869339 14116511))))) (n (n (n (n (quad 14366499 14619310 14874951 15133429) (quad 15394750 15658920 15925945 16195830)) (n (quad 16468580 16744200 17022694 17304066) (quad 17588320 17875459 18165486 18458404))) (n (n (quad 18754215 19052921 19354524 19659025) (quad 19966425 20276725 20589925 20906025)) (n (quad 21225025 21546925 21871725 22199425) (quad 22530025 22863525 23199925 23539225)))) (quadraticTree 5 23881425 345100 2900)))) (quadraticTree 8 36363025 437900 2900)) (quadraticTree 9 243121425 1180300 2900))
theorem rank_eq_106_49 : buildWUTables 106 49 = (baseRank_106_49, tailRank_106_49) := by
  decide +kernel
private theorem baseStats_106_49 : tailBase 106 49 = (153700, 11433975, 9391375, 920833375) := by decide +kernel
private theorem plateStats_106_49 : tailPlate 106 49 = (2900, 203925) := by decide +kernel
theorem groupStats_338_106_49 : statsWU 338 106 49 = (829400, 161439375, 56905900, 37278898975) :=
  statsWU_of_cached (by decide) baseStats_106_49 plateStats_106_49 (by decide +kernel)
theorem groupStats_339_106_49 : statsWU 339 106 49 = (832300, 162422475, 57109825, 37612169875) :=
  statsWU_of_cached (by decide) baseStats_106_49 plateStats_106_49 (by decide +kernel)
theorem groupStats_377_106_49 : statsWU 377 106 49 = (942500, 201929175, 64858975, 51788573375) :=
  statsWU_of_cached (by decide) baseStats_106_49 plateStats_106_49 (by decide +kernel)
theorem groupStats_378_106_49 : statsWU 378 106 49 = (945400, 203025375, 65062900, 52202936975) :=
  statsWU_of_cached (by decide) baseStats_106_49 plateStats_106_49 (by decide +kernel)

def baseRank_107_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2967 5985 9056) (quad 15088 21221 27456 36644)) (n (quad 45980 55464 67890 80508) (quad 93317 109054 125024 141225))) (n (n (quad 160337 179720 199371 221913) (quad 244761 267911 293929 320285)) (n (quad 346974 376505 406403 436662) (quad 469734 503199 537050 573682)))) (n (n (n (quad 610730 648186 688388 729026) (quad 770091 813864 858090 902759)) (n (quad 950095 997898 1046157 1097039) (quad 1148399 1200225 1254627 1309515))) (n (n (quad 1364876 1422763 1481141 1539996) (quad 1601324 1663145 1725445 1790163)) (n (quad 1855376 1921068 1989124 2057674) (quad 2126705 2198043 2269877 2342191))))) (n (n (n (n (quad 2416758 2491820 2567364 2645104) (quad 2723341 2802059 2882919 2964275)) (n (quad 3046114 3130038 3214460 3299364) (quad 3386299 3473731 3561647 3651537))) (n (n (quad 3741926 3832798 3925590 4018880) (quad 4112655 4208293 4304431 4401053)) (n (quad 4499484 4598414 4697830 4798998) (quad 4900667 5002821 5106673 5211025)))) (n (n (n (quad 5315864 5422344 5529326 5636794) (quad 5745849 5855405 5965449 6077023)) (n (quad 6189100 6301664 6415704 6530246) (quad 6645277 6761727 6878681 6996123))) (n (n (quad 7114930 7234240 7354040 7475148) (quad 7596761 7718863 7842219 7966079)) (n (quad 8090430 8215978 8342032 8468576) (quad 8596263 8724455 8853139 8982909)))))) (n (n (n (n (n (quad 9113186 9243954 9375754 9508060) (quad 9640859 9774633 9908915 10043689)) (n (quad 10179384 10315586 10452282 10589842) (quad 10727911 10866473 11005845 11145725))) (n (n (quad 11286100 11427228 11568866 11710998) (quad 11853829 11997169 12141005 12285483)) (n (quad 12430472 12575956 12722028 12868610) (quad 13015689 13163299 13311421 13460039)))) (n (n (n (quad 13609134 13758741 13908790 14059316) (quad 14210301 14361728 14513580 14665840)) (n (quad 14818492 14971520 15124908 15278641) (quad 15432704 15587082 15741761 15896727))) (n (n (quad 16051966 16207465 16363211 16519191) (quad 16675393 16831805 16988415 17145212)) (n (quad 17302185 17459323 17616616 17774054) (quad 17931627 18089326 18247142 18405066))))) (n (n (n (n (quad 18563090 18721206 18879406 19037683) (quad 19196030 19354440 19512907 19671425)) (n (quad 19829988 19988591 20147229 20305897) (quad 20464591 20623307 20782041 20940790))) (n (n (quad 21099551 21258321 21417098 21575880) (quad 21734665 21893452 22052240 22211028)) (n (quad 22369816 22528604 22687392 22846180) (quad 23004968 23163756 23322544 23481332)))) (quadraticTree 5 23640120 158788 0)))) (quadraticTree 8 28721336 158788 0)) (quadraticTree 9 69371064 158788 0))
def tailRank_107_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141245 151522)) (n (quad 162347 173739 185715 198295) (quad 211495 225335 239832 255005))))) (n (n (n (n (quad 270871 287450 304758 322815) (quad 341638 361246 381656 402888)) (n (quad 424958 447886 471689 496386) (quad 521994 548533 576019 604472))) (n (n (quad 633909 664349 695809 728309) (quad 761865 796497 832222 869059)) (n (quad 907025 946140 986420 1027885) (quad 1070552 1114440 1159566 1205950)))) (n (n (n (quad 1253608 1302560 1352823 1404416) (quad 1457356 1511663 1567353 1624446)) (n (quad 1682959 1742911 1804319 1867203) (quad 1931579 1997467 2064884 2133849))) (n (n (quad 2204379 2276494 2350210 2425547) (quad 2502522 2581154 2661460 2743460)) (n (quad 2827170 2912610 2999797 3088750) (quad 3179486 3272025 3366383 3462580)))))) (n (n (n (n (n (quad 3560633 3660561 3762381 3866113) (quad 3971773 4079381 4188954 4300511)) (n (quad 4414069 4529648 4647264 4766937) (quad 4888684 5012524 5138474 5266554))) (n (n (quad 5396780 5529172 5663747 5800524) (quad 5939520 6080755 6224245 6370010)) (n (quad 6518067 6668435 6821131 6976175) (quad 7133583 7293375 7455568 7620181)))) (n (n (n (quad 7787231 7956737 8128716 8303186) (quad 8480165 8659670 8841718 9026326)) (n (quad 9213510 9403286 9595670 9790677) (quad 9988322 10188620 10391585 10597231))) (n (n (quad 10805572 11016621 11230391 11446895) (quad 11666145 11888153 12112931 12340490)) (n (quad 12570841 12803995 13039962 13278752) (quad 13520375 13764840 14012156 14262332))))) (n (n (n (n (quad 14515376 14771296 15030100 15291795) (quad 15556388 15823886 16094295 16367621)) (n (quad 16643870 16923047 17205157 17490205) (quad 17778195 18069131 18363017 18659856))) (n (n (quad 18959651 19262405 19568120 19876798) (quad 20188441 20503050 20820626 21141170)) (n (quad 21464682 21791162 22120610 22453026) (quad 22788410 23126762 23468082 23812370)))) (quadraticTree 5 24159626 350224 2968)))) (quadraticTree 8 36838922 445200 2968)) (quadraticTree 9 247685642 1205008 2968))
theorem rank_eq_107_52 : buildWUTables 107 52 = (baseRank_107_52, tailRank_107_52) := by
  decide +kernel
private theorem baseStats_107_52 : tailBase 107 52 = (158788, 11928392, 9826730, 969857812) := by decide +kernel
private theorem plateStats_107_52 : tailPlate 107 52 = (2968, 211152) := by decide +kernel
theorem groupStats_288_107_52 : statsWU 288 107 52 = (698964, 118613152, 48256394, 23531118716) :=
  statsWU_of_cached (by decide) baseStats_107_52 plateStats_107_52 (by decide +kernel)
theorem groupStats_289_107_52 : statsWU 289 107 52 = (701932, 119470904, 48467546, 23779009044) :=
  statsWU_of_cached (by decide) baseStats_107_52 plateStats_107_52 (by decide +kernel)
theorem groupStats_290_107_52 : statsWU 290 107 52 = (704900, 120331624, 48678698, 24028617844) :=
  statsWU_of_cached (by decide) baseStats_107_52 plateStats_107_52 (by decide +kernel)
theorem groupStats_291_107_52 : statsWU 291 107 52 = (707868, 121195312, 48889850, 24279951052) :=
  statsWU_of_cached (by decide) baseStats_107_52 plateStats_107_52 (by decide +kernel)
theorem groupStats_292_107_52 : statsWU 292 107 52 = (710836, 122061968, 49101002, 24533014604) :=
  statsWU_of_cached (by decide) baseStats_107_52 plateStats_107_52 (by decide +kernel)
theorem groupStats_293_107_52 : statsWU 293 107 52 = (713804, 122931592, 49312154, 24787814436) :=
  statsWU_of_cached (by decide) baseStats_107_52 plateStats_107_52 (by decide +kernel)
theorem groupStats_294_107_52 : statsWU 294 107 52 = (716772, 123804184, 49523306, 25044356484) :=
  statsWU_of_cached (by decide) baseStats_107_52 plateStats_107_52 (by decide +kernel)
theorem groupStats_366_107_52 : statsWU 366 107 52 = (930468, 194430712, 64726250, 48478722852) :=
  statsWU_of_cached (by decide) baseStats_107_52 plateStats_107_52 (by decide +kernel)

def baseRank_108_55 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3024 6101 9230) (quad 15379 21631 27984 37350)) (n (quad 46866 56529 69195 82055) (quad 95105 111145 127420 143925))) (n (n (quad 163404 183156 203175 226149) (quad 249431 273014 299530 326386)) (n (quad 353574 383670 414135 444960) (quad 478665 512765 547250 584584)))) (n (n (n (quad 622336 660495 701469 742881) (quad 784719 829335 874406 919919)) (n (quad 968170 1016890 1066065 1117935) (quad 1170285 1223100 1278564 1334516))) (n (n (quad 1390940 1449964 1509481 1569474) (quad 1632015 1695051 1758564 1824570)) (n (quad 1891071 1958049 2027465 2097376) (quad 2167764 2240535 2313801 2387544))))) (n (n (n (n (quad 2463615 2540181 2617224 2696540) (quad 2776351 2856639 2939145 3022146)) (n (quad 3105624 3191265 3277401 3364014) (quad 3452735 3541951 3631644 3723390))) (n (n (quad 3815631 3908349 4003065 4098276) (quad 4193964 4291595 4389721 4488324)) (n (quad 4588815 4689801 4791264 4894560) (quad 4998351 5102619 5208665 5315206)))) (n (n (n (quad 5422224 5530965 5640201 5749914) (quad 5861295 5973171 6085524 6199490)) (n (quad 6313951 6428889 6545385 6662376) (quad 6779844 6898815 7018281 7138224))) (n (n (quad 7259615 7381501 7503864 7627620) (quad 7751871 7876599 8002665 8129226)) (n (quad 8256264 8384585 8513401 8642694) (quad 8773215 8904231 9035724 9168390)))))) (n (n (n (n (n (quad 9301551 9435189 9569945 9705196) (quad 9840924 9977715 10115001 10252764)) (n (quad 10391535 10530801 10670544 10811240) (quad 10952431 11094099 11236665 11379726))) (n (n (quad 11523264 11667645 11812521 11957874) (quad 12104015 12250651 12397764 12545610)) (n (quad 12693951 12842769 12992265 13142256) (quad 13292724 13443815 13595401 13747464)))) (n (n (n (quad 13900095 14053221 14206824 14360940) (quad 14515551 14670639 14826186 14982175)) (n (quad 15138589 15295411 15452625 15610215) (quad 15768165 15926460 16085085 16244025))) (n (n (quad 16403266 16562794 16722595 16882656) (quad 17042964 17203506 17364270 17525244)) (n (quad 17686416 17847775 18009310 18171010) (quad 18332865 18494865 18657000 18819261))))) (n (n (n (n (quad 18981639 19144125 19306711 19469389) (quad 19632151 19794990 19957899 20120871)) (n (quad 20283900 20446980 20610105 20773270) (quad 20936470 21099700 21262956 21426234))) (n (n (quad 21589530 21752841 21916164 22079496) (quad 22242835 22406179 22569526 22732875)) (n (quad 22896225 23059575 23222925 23386275) (quad 23549625 23712975 23876325 24039675)))) (quadraticTree 5 24203025 163350 0)))) (quadraticTree 8 29430225 163350 0)) (quadraticTree 9 71247825 163350 0))
def tailRank_108_55 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162354 173751 185735 198324) (quad 211536 225390 239904 255096))))) (n (n (n (n (quad 270985 287589 304926 323015) (quad 341874 361521 381975 403254)) (n (quad 425376 448360 472224 496986) (quad 522665 549279 576846 605385))) (n (n (quad 634914 665451 697015 729624) (quad 763296 798050 833904 870876)) (n (quad 908985 948249 988686 1030315) (quad 1073154 1117221 1162535 1209114)))) (n (n (n (quad 1256976 1306140 1356624 1408446) (quad 1461625 1516179 1572126 1629485)) (n (quad 1688274 1748511 1810215 1873404) (quad 1938096 2004310 2072064 2141376))) (n (n (quad 2212265 2284749 2358846 2434575) (quad 2511954 2591001 2671735 2754174)) (n (quad 2838336 2924240 3011904 3101346) (quad 3192585 3285639 3380526 3477265)))))) (n (n (n (n (n (quad 3575874 3676371 3778775 3883104) (quad 3989376 4097610 4207824 4320036)) (n (quad 4434265 4550529 4668846 4789235) (quad 4911714 5036301 5163015 5291874))) (n (n (quad 5422896 5556100 5691504 5829126) (quad 5968985 6111099 6255486 6402165)) (n (quad 6551154 6702471 6856135 7012164) (quad 7170576 7331390 7494624 7660296)))) (n (n (n (quad 7828425 7999029 8172126 8347735) (quad 8525874 8706561 8889814 9075650)) (n (quad 9264086 9455139 9648825 9845160) (quad 10044160 10245840 10450215 10657300))) (n (n (quad 10867109 11079656 11294955 11513019) (quad 11733861 11957494 12183930 12413181)) (n (quad 12645259 12880175 13117940 13358565) (quad 13602060 13848435 14097700 14349864))))) (n (n (n (n (quad 14604936 14862925 15123839 15387686) (quad 15654474 15924210 16196901 16472554)) (n (quad 16751175 17032770 17317345 17604905) (quad 17895455 18189000 18485544 18785091))) (n (n (quad 19087645 19393209 19701786 20013379) (quad 20327990 20645621 20966274 21289950)) (n (quad 21616650 21946375 22279125 22614900) (quad 22953700 23295525 23640375 23988250)))) (quadraticTree 5 24339150 353925 3025)))) (quadraticTree 8 37165150 450725 3025)) (quadraticTree 9 251286750 1225125 3025))
theorem rank_eq_108_55 : buildWUTables 108 55 = (baseRank_108_55, tailRank_108_55) := by
  decide +kernel
private theorem baseStats_108_55 : tailBase 108 55 = (163350, 12387375, 10209870, 1016663175) := by decide +kernel
private theorem plateStats_108_55 : tailPlate 108 55 = (3025, 217305) := by decide +kernel
theorem groupStats_302_108_55 : statsWU 302 108 55 = (753225, 133311750, 52584345, 27675277300) :=
  statsWU_of_cached (by decide) baseStats_108_55 plateStats_108_55 (by decide +kernel)

end Koala7000.Anchor25QCert
