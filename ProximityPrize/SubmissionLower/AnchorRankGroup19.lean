import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_48_23 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 623 1268 1936) (quad 3222 4550 5921 7902)) (n (quad 9942 12042 14741 17513) (quad 20359 23790 27305 30905))) (n (n (quad 35073 39333 43686 48587) (quad 53585 58681 64302 70022)) (n (quad 75842 82162 88581 95102) (quad 102096 109190 116386 124030)))) (n (n (n (quad 131773 139620 147888 156256) (quad 164728 173596 182563 191636)) (n (quad 201078 210620 220268 230260) (quad 240351 250550 261066 271682))) (n (n (quad 282406 293422 304537 315762) (quad 327252 338842 350542 362482)) (n (quad 374521 386672 399036 411500) (quad 424076 436840 449703 462680))))) (n (n (n (n (quad 475818 489056 502408 515896) (quad 529483 543186 556998 570910)) (n (quad 584938 599050 613262 627566) (quad 641954 656419 670954 685552))) (n (n (quad 700207 714913 729664 744455) (quad 759281 774137 789019 803923)) (n (quad 818845 833782 848731 863689) (quad 878654 893624 908597 923572)))) (quadraticTree 5 938548 14976 0))) (quadraticTree 7 1417780 14976 0)) (quadraticTree 8 3334708 14976 0)) (quadraticTree 9 7168564 14976 0))
def tailRank_48_23 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7874 9087 10432) (quad 11919 13555 15349 17309)))) (n (n (n (quad 19444 21761 24270 26978) (quad 29894 33026 36383 39972)) (n (quad 43803 47883 52221 56825) (quad 61704 66865 72318 78070))) (n (n (quad 84130 90506 97207 104240) (quad 111615 119339 127421 135869)) (n (quad 144692 153897 163494 173490) (quad 183894 194714 205959 217636))))) (n (n (n (n (quad 229755 242323 255349 268841) (quad 282808 297257 312198 327638)) (n (quad 343586 360050 377038 394558) (quad 412618 431225 450386 470108))) (n (n (quad 490397 511259 532700 554725) (quad 577339 600547 624353 648761)) (n (quad 673775 699398 725633 752483) (quad 779950 808036 836743 866072)))) (quadraticTree 5 896024 30576 624))) (quadraticTree 7 2183960 50544 624)) (quadraticTree 8 13725464 130416 624)) (quadraticTree 9 67479320 290160 624))
theorem rank_eq_48_23 : buildWUTables 48 23 = (baseRank_48_23, tailRank_48_23) := by
  decide +kernel
private theorem baseStats_48_23 : tailBase 48 23 = (14976, 499148, 411448, 18063604) := by decide +kernel
private theorem plateStats_48_23 : tailPlate 48 23 = (624, 19852) := by decide +kernel
theorem groupStats_183_48_23 : statsWU 183 48 23 = (99840, 10300940, 3111320, 1280967220) :=
  statsWU_of_cached (by decide) baseStats_48_23 plateStats_48_23 (by decide +kernel)
theorem groupStats_184_48_23 : statsWU 184 48 23 = (100464, 10415756, 3131172, 1302093364) :=
  statsWU_of_cached (by decide) baseStats_48_23 plateStats_48_23 (by decide +kernel)
theorem groupStats_185_48_23 : statsWU 185 48 23 = (101088, 10531196, 3151024, 1323449764) :=
  statsWU_of_cached (by decide) baseStats_48_23 plateStats_48_23 (by decide +kernel)

def baseRank_49_26 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 649 1321 2016) (quad 3356 4739 6165 8229)) (n (quad 10353 12537 15349 18235) (quad 21195 24770 28430 32175))) (n (n (quad 36519 40956 45486 50596) (quad 55804 61110 66974 72938)) (n (quad 79002 85599 92296 99093) (quad 106398 113802 121307 129294)))) (n (n (n (quad 137380 145567 154211 162953) (quad 171797 181072 190445 199920)) (n (quad 209801 219779 229860 240321) (quad 250879 261540 272556 283668))) (n (n (quad 294884 306429 318070 329815) (quad 341864 354008 366257 378784)) (n (quad 391406 404133 417113 430187) (quad 443367 456774 470275 483882))))) (n (n (n (n (quad 497691 511593 525602 539787) (quad 554065 568450 582986 597614)) (n (quad 612350 627211 642164 657225) (quad 672386 687639 702976 718390))) (n (n (quad 733874 749421 765025 780680) (quad 796380 812120 827895 843700)) (n (quad 859531 875384 891255 907141) (quad 923039 938946 954860 970779)))) (n (n (n (quad 986701 1002625 1018550 1034475) (quad 1050400 1066325 1082250 1098175)) (n (quad 1114100 1130025 1145950 1161875) (quad 1177800 1193725 1209650 1225575))) (quadraticTree 4 1241500 15925 0)))) (quadraticTree 7 1496300 15925 0)) (quadraticTree 8 3534700 15925 0)) (quadraticTree 9 7611500 15925 0))
def tailRank_49_26 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9089 10437) (quad 11927 13568 15368 17336)))) (n (n (n (quad 19480 21809 24331 27055) (quad 29989 33142 36522 40138)) (n (quad 43998 48111 52485 57129) (quad 62051 67260 72764 78572))) (n (n (quad 84692 91133 97903 105011) (quad 112465 120274 128446 136990)) (n (quad 145914 155227 164937 175053) (quad 185583 196536 207920 219744))))) (n (n (n (n (quad 232016 244745 257939 271607) (quad 285757 300398 315538 331186)) (n (quad 347350 364039 381261 399025) (quad 417339 436211 455649 475660))) (n (n (quad 496251 517429 539200 561570) (quad 584545 608130 632330 657150)) (n (quad 682594 708666 735370 762709) (quad 790686 819304 848565 878471)))) (n (n (n (quad 909024 940225 972075 1004575) (quad 1037725 1071525 1105975 1141075)) (n (quad 1176825 1213225 1250275 1287975) (quad 1326325 1365325 1404975 1445275))) (quadraticTree 4 1486225 41600 650)))) (quadraticTree 7 2229825 52000 650)) (quadraticTree 8 14169025 135200 650)) (quadraticTree 9 69996225 301600 650))
theorem rank_eq_49_26 : buildWUTables 49 26 = (baseRank_49_26, tailRank_49_26) := by
  decide +kernel
private theorem baseStats_49_26 : tailBase 49 26 = (15925, 542100, 447200, 20033000) := by decide +kernel
private theorem plateStats_49_26 : tailPlate 49 26 = (650, 21125) := by decide +kernel
theorem groupStats_187_49_26 : statsWU 187 49 26 = (106275, 11203400, 3383575, 1423529900) :=
  statsWU_of_cached (by decide) baseStats_49_26 plateStats_49_26 (by decide +kernel)
theorem groupStats_188_49_26 : statsWU 188 49 26 = (106925, 11325600, 3404700, 1446503500) :=
  statsWU_of_cached (by decide) baseStats_49_26 plateStats_49_26 (by decide +kernel)
theorem groupStats_189_49_26 : statsWU 189 49 26 = (107575, 11448450, 3425825, 1469722150) :=
  statsWU_of_cached (by decide) baseStats_49_26 plateStats_49_26 (by decide +kernel)
theorem groupStats_190_49_26 : statsWU 190 49 26 = (108225, 11571950, 3446950, 1493187150) :=
  statsWU_of_cached (by decide) baseStats_49_26 plateStats_49_26 (by decide +kernel)

def baseRank_67_31 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1183 2396 3643) (quad 6065 8548 11093 14805)) (n (quad 18604 22492 27535 32689) (quad 37956 44363 50902 57575))) (n (n (quad 65370 73315 81412 90610) (quad 99973 109503 120110 130894)) (n (quad 141857 153870 166069 178456) (quad 191863 205462 219255 234035)))) (n (n (n (quad 249010 264183 280308 296631) (quad 313154 330595 348234 366077)) (n (quad 384800 403724 422851 442824) (quad 462996 483375 504561 525949))) (n (n (quad 547543 569910 592477 615254) (quad 638765 662479 686402 711025)) (n (quad 735849 760886 786584 812486) (quad 838600 865341 892284 919443))))) (n (n (n (n (quad 947190 975142 1003309 1032030) (quad 1060954 1090097 1119755 1149619)) (n (quad 1179701 1210264 1241031 1272020) (quad 1303451 1335089 1366948 1399215))) (n (n (quad 1431687 1464384 1497450 1530724) (quad 1564222 1598055 1632094 1666361)) (n (quad 1700924 1735696 1770695 1805956) (quad 1841424 1877123 1913045 1949177)))) (n (n (n (quad 1985539 2022090 2058850 2095807) (quad 2132952 2170273 2207791 2245464)) (n (quad 2283313 2321327 2359496 2397810) (quad 2436259 2474834 2513526 2552326))) (n (n (quad 2591226 2630218 2669294 2708447) (quad 2747670 2786956 2826299 2865693)) (n (quad 2905132 2944611 2984125 3023669) (quad 3063239 3102831 3142441 3182066)))))) (n (n (n (n (n (quad 3221703 3261349 3301002 3340660) (quad 3380321 3419984 3459648 3499312)) (n (quad 3538976 3578640 3618304 3657968) (quad 3697632 3737296 3776960 3816624))) (quadraticTree 4 3856288 39664 0)) (quadraticTree 5 4490912 39664 0)) (quadraticTree 6 5760160 39664 0))) (quadraticTree 8 8298656 39664 0)) (quadraticTree 9 18452640 39664 0))
def tailRank_67_31 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21944 24528 27331) (quad 30365 33640 37169 40961)) (n (quad 45030 49385 54040 59004) (quad 64291 69910 75875 82195))) (n (n (quad 88884 95951 103410 111270) (quad 119545 128244 137381 146965)) (n (quad 157010 167525 178524 190016) (quad 202015 214530 227575 241159))))) (n (n (n (n (quad 255296 269995 285270 301130) (quad 317589 334656 352345 370665)) (n (quad 389630 409249 429536 450500) (quad 472155 494510 517579 541371))) (n (n (quad 565900 591175 617210 644014) (quad 671601 699980 729165 759165)) (n (quad 789994 821661 854180 887560) (quad 921815 956954 992991 1029935)))) (n (n (n (quad 1067800 1106595 1146333 1187024) (quad 1228680 1271311 1314929 1359544)) (n (quad 1405167 1451809 1499480 1548190) (quad 1597949 1648766 1700650 1753610))) (n (n (quad 1807654 1862790 1919026 1976369) (quad 2034826 2094404 2155109 2216947)) (n (quad 2279924 2344045 2409315 2475739) (quad 2543321 2612065 2681975 2753054)))))) (n (n (n (n (n (quad 2825305 2898731 2973334 3049116) (quad 3126079 3204224 3283552 3364064)) (n (quad 3445760 3528640 3612704 3697952) (quad 3784384 3872000 3960800 4050784))) (quadraticTree 4 4141952 92352 1184)) (quadraticTree 5 5761664 111296 1184)) (quadraticTree 6 9910400 149184 1184))) (quadraticTree 8 21845120 224960 1184)) (quadraticTree 9 118080640 528064 1184))
theorem rank_eq_67_31 : buildWUTables 67 31 = (baseRank_67_31, tailRank_67_31) := by
  decide +kernel
private theorem baseStats_67_31 : tailBase 67 31 = (39664, 1855328, 1524848, 94091888) := by decide +kernel
private theorem plateStats_67_31 : tailPlate 67 31 = (1184, 52560) := by decide +kernel
theorem groupStats_143_67_31 : statsWU 143 67 31 = (130832, 11427968, 5571968, 1144256080) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_144_67_31 : statsWU 144 67 31 = (132016, 11598464, 5624528, 1168807504) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_145_67_31 : statsWU 145 67 31 = (133200, 11770144, 5677088, 1193701104) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_146_67_31 : statsWU 146 67 31 = (134384, 11943008, 5729648, 1218939248) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_147_67_31 : statsWU 147 67 31 = (135568, 12117056, 5782208, 1244524304) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_148_67_31 : statsWU 148 67 31 = (136752, 12292288, 5834768, 1270458640) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_149_67_31 : statsWU 149 67 31 = (137936, 12468704, 5887328, 1296744624) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_150_67_31 : statsWU 150 67 31 = (139120, 12646304, 5939888, 1323384624) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_151_67_31 : statsWU 151 67 31 = (140304, 12825088, 5992448, 1350381008) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_152_67_31 : statsWU 152 67 31 = (141488, 13005056, 6045008, 1377736144) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_153_67_31 : statsWU 153 67 31 = (142672, 13186208, 6097568, 1405452400) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_154_67_31 : statsWU 154 67 31 = (143856, 13368544, 6150128, 1433532144) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_155_67_31 : statsWU 155 67 31 = (145040, 13552064, 6202688, 1461977744) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_156_67_31 : statsWU 156 67 31 = (146224, 13736768, 6255248, 1490791568) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_157_67_31 : statsWU 157 67 31 = (147408, 13922656, 6307808, 1519975984) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_158_67_31 : statsWU 158 67 31 = (148592, 14109728, 6360368, 1549533360) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_159_67_31 : statsWU 159 67 31 = (149776, 14297984, 6412928, 1579466064) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_160_67_31 : statsWU 160 67 31 = (150960, 14487424, 6465488, 1609776464) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_161_67_31 : statsWU 161 67 31 = (152144, 14678048, 6518048, 1640466928) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_162_67_31 : statsWU 162 67 31 = (153328, 14869856, 6570608, 1671539824) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_163_67_31 : statsWU 163 67 31 = (154512, 15062848, 6623168, 1702997520) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_164_67_31 : statsWU 164 67 31 = (155696, 15257024, 6675728, 1734842384) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_165_67_31 : statsWU 165 67 31 = (156880, 15452384, 6728288, 1767076784) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_166_67_31 : statsWU 166 67 31 = (158064, 15648928, 6780848, 1799703088) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_167_67_31 : statsWU 167 67 31 = (159248, 15846656, 6833408, 1832723664) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_168_67_31 : statsWU 168 67 31 = (160432, 16045568, 6885968, 1866140880) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_169_67_31 : statsWU 169 67 31 = (161616, 16245664, 6938528, 1899957104) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_170_67_31 : statsWU 170 67 31 = (162800, 16446944, 6991088, 1934174704) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_171_67_31 : statsWU 171 67 31 = (163984, 16649408, 7043648, 1968796048) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_172_67_31 : statsWU 172 67 31 = (165168, 16853056, 7096208, 2003823504) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_173_67_31 : statsWU 173 67 31 = (166352, 17057888, 7148768, 2039259440) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_174_67_31 : statsWU 174 67 31 = (167536, 17263904, 7201328, 2075106224) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_175_67_31 : statsWU 175 67 31 = (168720, 17471104, 7253888, 2111366224) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_176_67_31 : statsWU 176 67 31 = (169904, 17679488, 7306448, 2148041808) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_177_67_31 : statsWU 177 67 31 = (171088, 17889056, 7359008, 2185135344) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_178_67_31 : statsWU 178 67 31 = (172272, 18099808, 7411568, 2222649200) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_180_67_31 : statsWU 180 67 31 = (174640, 18524864, 7516688, 2298947344) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_181_67_31 : statsWU 181 67 31 = (175824, 18739168, 7569248, 2337736368) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_185_67_31 : statsWU 185 67 31 = (180560, 19608224, 7779488, 2497214064) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_244_67_31 : statsWU 244 67 31 = (250416, 34627264, 10880528, 5746565904) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_245_67_31 : statsWU 245 67 31 = (251600, 34917344, 10933088, 5817635504) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_248_67_31 : statsWU 248 67 31 = (255152, 35794688, 11090768, 6034341840) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_249_67_31 : statsWU 249 67 31 = (256336, 36089504, 11143328, 6107751024) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_250_67_31 : statsWU 250 67 31 = (257520, 36385504, 11195888, 6181751024) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_251_67_31 : statsWU 251 67 31 = (258704, 36682688, 11248448, 6256344208) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_252_67_31 : statsWU 252 67 31 = (259888, 36981056, 11301008, 6331532944) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_253_67_31 : statsWU 253 67 31 = (261072, 37280608, 11353568, 6407319600) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_254_67_31 : statsWU 254 67 31 = (262256, 37581344, 11406128, 6483706544) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_255_67_31 : statsWU 255 67 31 = (263440, 37883264, 11458688, 6560696144) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_256_67_31 : statsWU 256 67 31 = (264624, 38186368, 11511248, 6638290768) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_257_67_31 : statsWU 257 67 31 = (265808, 38490656, 11563808, 6716492784) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_258_67_31 : statsWU 258 67 31 = (266992, 38796128, 11616368, 6795304560) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_259_67_31 : statsWU 259 67 31 = (268176, 39102784, 11668928, 6874728464) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_260_67_31 : statsWU 260 67 31 = (269360, 39410624, 11721488, 6954766864) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_261_67_31 : statsWU 261 67 31 = (270544, 39719648, 11774048, 7035422128) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_262_67_31 : statsWU 262 67 31 = (271728, 40029856, 11826608, 7116696624) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_263_67_31 : statsWU 263 67 31 = (272912, 40341248, 11879168, 7198592720) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)

def baseRank_68_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1224 2481 3770) (quad 6279 8851 11484 15330)) (n (quad 19266 23289 28515 33855) (quad 39305 45945 52720 59625))) (n (n (quad 67704 75936 84315 93849) (quad 103551 113414 124410 135586)) (n (quad 146934 159390 172035 184860) (quad 198765 212865 227150 242484)))) (n (n (n (quad 258016 273735 290469 307401) (quad 324520 342619 360916 379400)) (n (quad 398829 418456 438270 458994) (quad 479916 501025 523009 545191))) (n (n (quad 567560 590769 614176 637770) (quad 662169 686766 711550 737104)) (n (quad 762856 788795 815469 842341) (quad 869400 897159 925116 953260))))) (n (n (n (n (quad 982069 1011076 1040270 1070094) (quad 1100116 1130325 1161129 1192131)) (n (quad 1223320 1255069 1287016 1319150) (quad 1351809 1384666 1417710 1451244))) (n (n (quad 1484976 1518895 1553269 1587841) (quad 1622600 1657779 1693156 1728720)) (n (quad 1764669 1800816 1837150 1873834) (quad 1910716 1947785 1985169 2022751)))) (n (n (n (quad 2060520 2098569 2136816 2175250) (quad 2213929 2252806 2291870 2331144)) (n (quad 2370616 2410275 2450110 2490110) (quad 2530265 2570565 2611000 2651561))) (n (n (quad 2692239 2733025 2773911 2814889) (quad 2855951 2897090 2938299 2979571)) (n (quad 3020900 3062280 3103705 3145170) (quad 3186670 3228200 3269756 3311334)))))) (n (n (n (n (n (quad 3352930 3394541 3436164 3477796) (quad 3519435 3561079 3602726 3644375)) (n (quad 3686025 3727675 3769325 3810975) (quad 3852625 3894275 3935925 3977575))) (quadraticTree 4 4019225 41650 0)) (quadraticTree 5 4685625 41650 0)) (quadraticTree 6 6018425 41650 0))) (quadraticTree 8 8684025 41650 0)) (quadraticTree 9 19346425 41650 0))
def tailRank_68_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30380 33666 37209 41020)) (n (quad 45111 49494 54180 59181) (quad 64509 70175 76191 82569))) (n (n (quad 89320 96456 103989 111930) (quad 120291 129084 138320 148011)) (n (quad 158169 168805 179931 191559) (quad 203700 216366 229569 243320))))) (n (n (n (n (quad 257631 272514 287980 304041) (quad 320709 337995 355911 374469)) (n (quad 393680 413556 434109 455350) (quad 477291 499944 523320 547431))) (n (n (quad 572289 597905 624291 651459) (quad 679420 708186 737769 768180)) (n (quad 799431 831534 864500 898341) (quad 933069 968695 1005231 1042689)))) (n (n (n (quad 1081080 1120416 1160709 1201970) (quad 1244211 1287444 1331680 1376931)) (n (quad 1423209 1470525 1518890 1568315) (quad 1618810 1670385 1723050 1776814))) (n (n (quad 1831686 1887675 1944789 2003036) (quad 2062424 2122960 2184651 2247504)) (n (quad 2311525 2376720 2443095 2510655) (quad 2579405 2649350 2720494 2792841)))))) (n (n (n (n (n (quad 2866395 2941159 3017136 3094329) (quad 3172740 3252371 3333224 3415300)) (n (quad 3498600 3583125 3668875 3755850) (quad 3844050 3933475 4024125 4116000))) (quadraticTree 4 4209100 94325 1225)) (quadraticTree 5 5865300 113925 1225)) (quadraticTree 6 10118500 153125 1225))) (quadraticTree 8 22388100 231525 1225)) (quadraticTree 9 121642500 545125 1225))
theorem rank_eq_68_34 : buildWUTables 68 34 = (baseRank_68_34, tailRank_68_34) := by
  decide +kernel
private theorem baseStats_68_34 : tailBase 68 34 = (41650, 1978375, 1631490, 101855075) := by decide +kernel
private theorem plateStats_68_34 : tailPlate 68 34 = (1225, 55335) := by decide +kernel
theorem groupStats_242_68_34 : statsWU 242 68 34 = (256025, 35206500, 11315115, 5799299450) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_243_68_34 : statsWU 243 68 34 = (257250, 35504175, 11370450, 5871634475) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_244_68_34 : statsWU 244 68 34 = (258475, 35803075, 11425785, 5944566075) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_245_68_34 : statsWU 245 68 34 = (259700, 36103200, 11481120, 6018096700) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_246_68_34 : statsWU 246 68 34 = (260925, 36404550, 11536455, 6092228800) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_247_68_34 : statsWU 247 68 34 = (262150, 36707125, 11591790, 6166964825) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_248_68_34 : statsWU 248 68 34 = (263375, 37010925, 11647125, 6242307225) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_249_68_34 : statsWU 249 68 34 = (264600, 37315950, 11702460, 6318258450) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_250_68_34 : statsWU 250 68 34 = (265825, 37622200, 11757795, 6394820950) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_251_68_34 : statsWU 251 68 34 = (267050, 37929675, 11813130, 6471997175) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_253_68_34 : statsWU 253 68 34 = (269500, 38548300, 11923800, 6628200600) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_258_68_34 : statsWU 258 68 34 = (275625, 40116300, 12200475, 7029620850) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_259_68_34 : statsWU 259 68 34 = (276850, 40433575, 12255810, 7111795075) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_263_68_34 : statsWU 263 68 34 = (281750, 41714925, 12477150, 7446874225) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_264_68_34 : statsWU 264 68 34 = (282975, 42038325, 12532485, 7532251825) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)

def baseRank_69_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1259 2551 3876) (quad 6456 9099 11805 15759)) (n (quad 19803 23937 29309 34795) (quad 40395 47220 54180 61275))) (n (n (quad 69579 78036 86646 96446) (quad 106414 116550 127854 139338)) (n (quad 151002 163809 176805 189990) (quad 204290 218785 233475 249249)))) (n (n (n (quad 265221 281391 298611 316029) (quad 333646 352277 371106 390134)) (n (quad 410141 430345 450749 472096) (quad 493640 515384 538036 560884))) (n (n (quad 583933 607854 631971 656289) (quad 681444 706794 732346 758699)) (n (quad 785247 811997 839513 867223) (quad 895136 923779 952616 981656))))) (n (n (n (n (quad 1011391 1041319 1071451 1102242) (quad 1133226 1164414 1196226 1228230)) (n (quad 1260439 1293236 1326225 1359419) (quad 1393166 1427104 1461248 1495909))) (n (n (quad 1530761 1565819 1601359 1637089) (quad 1673026 1709409 1745982 1782762)) (n (quad 1819953 1857333 1894921 1932884) (quad 1971036 2009396 2048096 2086984)))) (n (n (n (quad 2126081 2165482 2205071 2244869) (quad 2284936 2325190 2365654 2406351)) (n (quad 2447235 2488329 2529621 2571100) (quad 2612755 2654575 2696550 2738670))) (n (n (quad 2780925 2823306 2865804 2908410) (quad 2951116 2993914 3036796 3079755)) (n (quad 3122784 3165876 3209025 3252225) (quad 3295470 3338755 3382075 3425425)))))) (n (n (n (n (n (quad 3468801 3512199 3555615 3599046) (quad 3642489 3685941 3729400 3772864)) (n (quad 3816331 3859800 3903270 3946740) (quad 3990210 4033680 4077150 4120620))) (quadraticTree 4 4164090 43470 0)) (quadraticTree 5 4859610 43470 0)) (quadraticTree 6 6250650 43470 0))) (quadraticTree 8 9032730 43470 0)) (quadraticTree 9 20161050 43470 0))
def tailRank_69_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30380 33667 37211 41024)) (n (quad 45118 49505 54196 59204) (quad 64540 70216 76244 82636))) (n (n (quad 89403 96558 104112 112077) (quad 120465 129288 138557 148285)) (n (quad 158483 169163 180337 192017) (quad 204214 216941 230209 244030))))) (n (n (n (n (quad 258416 273379 288930 305082) (quad 321846 339234 357258 375930)) (n (quad 395261 415264 435950 457331) (quad 479419 502226 525763 550043))) (n (n (quad 575077 600877 627455 654823) (quad 682992 711975 741783 772428)) (n (quad 803922 836277 869504 903616) (quad 938624 974540 1011376 1049144)))) (n (n (n (quad 1087855 1127522 1168156 1209769) (quad 1252373 1295980 1340601 1386249)) (n (quad 1432935 1480671 1529469 1579340) (quad 1630295 1682345 1735500 1789770))) (n (n (quad 1845165 1901694 1959366 2018190) (quad 2078174 2139326 2201654 2265165)) (n (quad 2329866 2395764 2462865 2531175) (quad 2600700 2671445 2743415 2816615)))))) (n (n (n (n (n (quad 2891049 2966721 3043635 3121794) (quad 3201201 3281859 3363770 3446936)) (n (quad 3531359 3617040 3703980 3792180) (quad 3881640 3972360 4064340 4157580))) (quadraticTree 4 4252080 95760 1260)) (quadraticTree 5 5935440 115920 1260)) (quadraticTree 6 10269840 156240 1260))) (quadraticTree 8 22809360 236880 1260)) (quadraticTree 9 124577040 559440 1260))
theorem rank_eq_69_37 : buildWUTables 69 37 = (baseRank_69_37, tailRank_69_37) := by
  decide +kernel
private theorem baseStats_69_37 : tailBase 69 37 = (43470, 2095590, 1727880, 109491900) := by decide +kernel
private theorem plateStats_69_37 : tailPlate 69 37 = (1260, 57750) := by decide +kernel
theorem groupStats_248_69_37 : statsWU 248 69 37 = (270270, 38043390, 12122880, 6419559300) :=
  statsWU_of_cached (by decide) baseStats_69_37 plateStats_69_37 (by decide +kernel)
theorem groupStats_252_69_37 : statsWU 252 69 37 = (275310, 39305910, 12353880, 6735826860) :=
  statsWU_of_cached (by decide) baseStats_69_37 plateStats_69_37 (by decide +kernel)
theorem groupStats_253_69_37 : statsWU 253 69 37 = (276570, 39624690, 12411630, 6816478200) :=
  statsWU_of_cached (by decide) baseStats_69_37 plateStats_69_37 (by decide +kernel)
theorem groupStats_254_69_37 : statsWU 254 69 37 = (277830, 39944730, 12469380, 6897768360) :=
  statsWU_of_cached (by decide) baseStats_69_37 plateStats_69_37 (by decide +kernel)
theorem groupStats_255_69_37 : statsWU 255 69 37 = (279090, 40266030, 12527130, 6979699860) :=
  statsWU_of_cached (by decide) baseStats_69_37 plateStats_69_37 (by decide +kernel)
theorem groupStats_257_69_37 : statsWU 257 69 37 = (281610, 40912410, 12642630, 7145496960) :=
  statsWU_of_cached (by decide) baseStats_69_37 plateStats_69_37 (by decide +kernel)

def baseRank_87_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1977 3995 6056) (quad 10088 14201 18396 24554)) (n (quad 30830 37224 45570 54068) (quad 62717 73304 84074 95025))) (n (n (quad 107897 120980 134271 149463) (quad 164891 180551 198089 215885)) (n (quad 233934 253835 274013 294462) (quad 316734 339299 362150 386792)))) (n (n (n (quad 411740 436986 463988 491306) (quad 518931 548274 577940 607919)) (n (quad 639575 671558 703857 737789) (quad 772050 806628 842795 879291))) (n (n (quad 916106 954463 993151 1032157) (quad 1072661 1113495 1154649 1197254)) (n (quad 1240191 1283447 1328110 1373104) (quad 1418419 1465094 1512102 1559430))))) (n (n (n (n (quad 1608074 1657050 1706348 1756915) (quad 1807816 1859038 1911485 1964265)) (n (quad 2017368 2071649 2126265 2181203) (quad 2237275 2293681 2350411 2408228))) (n (n (quad 2466381 2524857 2584376 2644230) (quad 2704409 2765584 2827096 2888932)) (n (quad 2951720 3014844 3078294 3142649) (quad 3207342 3272360 3338239 3404455)))) (n (n (n (quad 3470998 3538355 3606051 3674073) (quad 3742865 3811995 3881453 3951634)) (n (quad 4022155 4093003 4164530 4236396) (quad 4308591 4381418 4454586 4528082))) (n (n (quad 4602166 4676590 4751344 4826639) (quad 4902276 4978242 5054705 5131509)) (n (quad 5208644 5286229 5364157 5442415) (quad 5521079 5600085 5679423 5759120)))))) (n (n (n (n (n (quad 5839161 5919533 6000220 6081251) (quad 6162569 6244202 6326136 6408357)) (n (quad 6490851 6573605 6656606 6739841) (quad 6823298 6906965 6990830 7074882))) (n (n (quad 7159110 7243503 7328051 7412744) (quad 7497572 7582526 7667597 7752776)) (n (quad 7838055 7923426 8008881 8094413) (quad 8180015 8265680 8351402 8437175)))) (n (n (n (quad 8522993 8608851 8694744 8780667) (quad 8866616 8952587 9038576 9124580)) (n (quad 9210596 9296621 9382653 9468690) (quad 9554730 9640772 9726815 9812858))) (quadraticTree 4 9898901 86043 0))) (quadraticTree 6 11275589 86043 0))) (quadraticTree 8 16782341 86043 0)) (quadraticTree 9 38809349 86043 0))
def tailRank_87_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64739 70497 76628 83148))) (n (n (quad 90070 97411 105184 113405) (quad 122088 131249 140901 151061)) (n (quad 161742 172960 184729 197065) (quad 209981 223494 237617 252366))))) (n (n (n (n (quad 267755 283800 300514 317914) (quad 336013 354827 374370 394658)) (n (quad 415704 437525 460134 483547) (quad 507778 532843 558755 585531))) (n (n (quad 613184 641730 671183 701559) (quad 732871 765136 798367 832580)) (n (quad 867789 904010 941256 979544) (quad 1018887 1059301 1100800 1143400)))) (n (n (n (quad 1187114 1231959 1277948 1325097) (quad 1373420 1422933 1473649 1525585)) (n (quad 1578754 1633172 1688853 1745813) (quad 1804065 1863626 1924509 1986730))) (n (n (quad 2050303 2115244 2181566 2249286) (quad 2318417 2388975 2460974 2534430)) (n (quad 2609356 2685769 2763682 2843111) (quad 2924070 3006575 3090639 3176279)))))) (n (n (n (n (n (quad 3263508 3352342 3442795 3534882) (quad 3628617 3724015 3821090 3919856)) (n (quad 4020327 4122516 4226436 4332100) (quad 4439520 4548708 4659676 4772435))) (n (n (quad 4886996 5003370 5121567 5241597) (quad 5363470 5487195 5612781 5740237)) (n (quad 5869571 6000791 6133905 6268920) (quad 6405843 6544681 6685440 6828126)))) (n (n (n (quad 6972745 7119302 7267802 7418250) (quad 7570650 7725006 7881322 8039601)) (n (quad 8199846 8362060 8526245 8692403) (quad 8860536 9030645 9202731 9376795))) (quadraticTree 4 9552837 178020 1978))) (quadraticTree 6 12638517 209668 1978))) (quadraticTree 8 30044917 336260 1978)) (quadraticTree 9 180689397 842628 1978))
theorem rank_eq_87_42 : buildWUTables 87 42 = (baseRank_87_42, tailRank_87_42) := by
  decide +kernel
private theorem baseStats_87_42 : tailBase 87 42 = (86043, 5244667, 4320425, 346212307) := by decide +kernel
private theorem plateStats_87_42 : tailPlate 87 42 = (1978, 114337) := by decide +kernel
theorem groupStats_259_87_42 : statsWU 259 87 42 = (428237, 64444229, 24100726, 11441168369) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_260_87_42 : statsWU 260 87 42 = (430215, 64958509, 24215063, 11574881169) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_264_87_42 : statsWU 264 87 42 = (438127, 67035409, 24672411, 12120077309) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_265_87_42 : statsWU 265 87 42 = (440105, 67559579, 24786748, 12258982359) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_266_87_42 : statsWU 266 87 42 = (442083, 68085727, 24901085, 12398937727) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_267_87_42 : statsWU 267 87 42 = (444061, 68613853, 25015422, 12539947369) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_268_87_42 : statsWU 268 87 42 = (446039, 69143957, 25129759, 12682015241) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_269_87_42 : statsWU 269 87 42 = (448017, 69676039, 25244096, 12825145299) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_270_87_42 : statsWU 270 87 42 = (449995, 70210099, 25358433, 12969341499) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_271_87_42 : statsWU 271 87 42 = (451973, 70746137, 25472770, 13114607797) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_272_87_42 : statsWU 272 87 42 = (453951, 71284153, 25587107, 13260948149) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_273_87_42 : statsWU 273 87 42 = (455929, 71824147, 25701444, 13408366511) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_274_87_42 : statsWU 274 87 42 = (457907, 72366119, 25815781, 13556866839) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_275_87_42 : statsWU 275 87 42 = (459885, 72910069, 25930118, 13706453089) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_276_87_42 : statsWU 276 87 42 = (461863, 73455997, 26044455, 13857129217) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_277_87_42 : statsWU 277 87 42 = (463841, 74003903, 26158792, 14008899179) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_278_87_42 : statsWU 278 87 42 = (465819, 74553787, 26273129, 14161766931) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_279_87_42 : statsWU 279 87 42 = (467797, 75105649, 26387466, 14315736429) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_280_87_42 : statsWU 280 87 42 = (469775, 75659489, 26501803, 14470811629) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_281_87_42 : statsWU 281 87 42 = (471753, 76215307, 26616140, 14626996487) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_282_87_42 : statsWU 282 87 42 = (473731, 76773103, 26730477, 14784294959) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_283_87_42 : statsWU 283 87 42 = (475709, 77332877, 26844814, 14942711001) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_284_87_42 : statsWU 284 87 42 = (477687, 77894629, 26959151, 15102248569) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_285_87_42 : statsWU 285 87 42 = (479665, 78458359, 27073488, 15262911619) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_286_87_42 : statsWU 286 87 42 = (481643, 79024067, 27187825, 15424704107) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_287_87_42 : statsWU 287 87 42 = (483621, 79591753, 27302162, 15587629989) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_288_87_42 : statsWU 288 87 42 = (485599, 80161417, 27416499, 15751693221) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_295_87_42 : statsWU 295 87 42 = (499445, 84204449, 28216858, 16932313949) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)

def baseRank_88_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2024 4091 6200) (quad 10329 14541 18834 25140)) (n (quad 31566 38109 46655 55355) (quad 64205 75045 86070 97275))) (n (n (quad 110454 123846 137445 152999) (quad 168791 184814 202770 220986)) (n (quad 239454 259830 280485 301410) (quad 324215 347315 370700 395934)))) (n (n (n (quad 421476 447315 474969 502941) (quad 531219 561275 591656 622349)) (n (quad 654780 687540 720615 755385) (quad 790485 825900 862965 900360))) (n (n (quad 938070 977385 1017030 1056990) (quad 1098510 1140360 1182525 1226205)) (n (quad 1270215 1314540 1360335 1406460) (quad 1452900 1500765 1548960 1597470))))) (n (n (n (n (quad 1647360 1697580 1748115 1799985) (quad 1852185 1904700 1958505 2012640)) (n (quad 2067090 2122785 2178810 2235150) (quad 2292690 2350560 2408745 2468085))) (n (n (quad 2527755 2587740 2648835 2710260) (quad 2772000 2834805 2897940 2961390)) (n (quad 3025860 3090660 3155775 3221865) (quad 3288285 3355020 3422685 3490680)))) (n (n (n (quad 3558990 3628185 3697710 3767550) (quad 3838230 3909240 3980565 4052685)) (n (quad 4125135 4197900 4271415 4345260) (quad 4419420 4494285 4569480 4644990))) (n (n (quad 4721160 4797660 4874475 4951905) (quad 5029665 5107740 5186385 5265360)) (n (quad 5344650 5424465 5504610 5585070) (quad 5666010 5747280 5828865 5910885)))))) (n (n (n (n (n (quad 5993235 6075900 6158955 6242340) (quad 6326040 6410085 6494460 6579150)) (n (quad 6664141 6749419 6834970 6920781) (quad 7006839 7093131 7179645 7266369))) (n (n (quad 7353291 7440400 7527685 7615135) (quad 7702740 7790490 7878375 7966386)) (n (quad 8054514 8142750 8231086 8319514) (quad 8408026 8496615 8585274 8673996)))) (n (n (n (quad 8762775 8851605 8940480 9029395) (quad 9118345 9207325 9296331 9385359)) (n (quad 9474405 9563466 9652539 9741621) (quad 9830710 9919804 10008901 10098000))) (quadraticTree 4 10187100 89100 0))) (quadraticTree 6 11612700 89100 0))) (quadraticTree 8 17315100 89100 0)) (quadraticTree 9 40124700 89100 0))
def tailRank_88_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76635 83160))) (n (n (quad 90090 97440 105225 113460) (quad 122160 131340 141015 151200)) (n (quad 161910 173160 184965 197340) (quad 210300 223860 238035 252840))))) (n (n (n (n (quad 268290 284400 301185 318660) (quad 336840 355740 375375 395760)) (n (quad 416910 438840 461565 485100) (quad 509460 534660 560715 587640))) (n (n (quad 615450 644160 673785 704340) (quad 735840 768300 801735 836160)) (n (quad 871590 908040 945525 984060) (quad 1023660 1064340 1106115 1149000)))) (n (n (n (quad 1193010 1238160 1284465 1331940) (quad 1380600 1430460 1481535 1533840)) (n (quad 1587390 1642200 1698285 1755660) (quad 1814340 1874340 1935675 1998360))) (n (n (quad 2062410 2127840 2194665 2262900) (quad 2332560 2403660 2476215 2550240)) (n (quad 2625750 2702760 2781285 2861340) (quad 2942940 3026100 3110835 3197160)))))) (n (n (n (n (n (quad 3285090 3374640 3465825 3558660) (quad 3653160 3749340 3847215 3946800)) (n (quad 4048109 4151156 4255955 4362519) (quad 4470861 4580994 4692930 4806681))) (n (n (quad 4922259 5039675 5158940 5280065) (quad 5403060 5527935 5654700 5783364)) (n (quad 5913936 6046425 6180839 6317186) (quad 6455474 6595710 6737901 6882054)))) (n (n (n (quad 7028175 7176270 7326345 7478405) (quad 7632455 7788500 7946544 8106591)) (n (quad 8268645 8432709 8598786 8766879) (quad 8936990 9109121 9283274 9459450))) (quadraticTree 4 9637650 180225 2025))) (quadraticTree 6 12764250 212625 2025))) (quadraticTree 8 30454650 342225 2025)) (quadraticTree 9 184160250 860625 2025))
theorem rank_eq_88_45 : buildWUTables 88 45 = (baseRank_88_45, tailRank_88_45) := by
  decide +kernel
private theorem baseStats_88_45 : tailBase 88 45 = (89100, 5494500, 4529580, 366913800) := by decide +kernel
private theorem plateStats_88_45 : tailPlate 88 45 = (2025, 118470) := by decide +kernel
theorem groupStats_259_88_45 : statsWU 259 88 45 = (437400, 65924550, 24906420, 11710174050) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_260_88_45 : statsWU 260 88 45 = (439425, 66451050, 25024890, 11847064050) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_261_88_45 : statsWU 261 88 45 = (441450, 66979575, 25143360, 11985009075) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_262_88_45 : statsWU 262 88 45 = (443475, 67510125, 25261830, 12124013175) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_263_88_45 : statsWU 263 88 45 = (445500, 68042700, 25380300, 12264080400) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_264_88_45 : statsWU 264 88 45 = (447525, 68577300, 25498770, 12405214800) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_265_88_45 : statsWU 265 88 45 = (449550, 69113925, 25617240, 12547420425) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_266_88_45 : statsWU 266 88 45 = (451575, 69652575, 25735710, 12690701325) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_267_88_45 : statsWU 267 88 45 = (453600, 70193250, 25854180, 12835061550) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_268_88_45 : statsWU 268 88 45 = (455625, 70735950, 25972650, 12980505150) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_269_88_45 : statsWU 269 88 45 = (457650, 71280675, 26091120, 13127036175) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_270_88_45 : statsWU 270 88 45 = (459675, 71827425, 26209590, 13274658675) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_271_88_45 : statsWU 271 88 45 = (461700, 72376200, 26328060, 13423376700) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_272_88_45 : statsWU 272 88 45 = (463725, 72927000, 26446530, 13573194300) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_273_88_45 : statsWU 273 88 45 = (465750, 73479825, 26565000, 13724115525) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_274_88_45 : statsWU 274 88 45 = (467775, 74034675, 26683470, 13876144425) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_275_88_45 : statsWU 275 88 45 = (469800, 74591550, 26801940, 14029285050) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_276_88_45 : statsWU 276 88 45 = (471825, 75150450, 26920410, 14183541450) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_277_88_45 : statsWU 277 88 45 = (473850, 75711375, 27038880, 14338917675) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_278_88_45 : statsWU 278 88 45 = (475875, 76274325, 27157350, 14495417775) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_279_88_45 : statsWU 279 88 45 = (477900, 76839300, 27275820, 14653045800) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_280_88_45 : statsWU 280 88 45 = (479925, 77406300, 27394290, 14811805800) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_281_88_45 : statsWU 281 88 45 = (481950, 77975325, 27512760, 14971701825) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_282_88_45 : statsWU 282 88 45 = (483975, 78546375, 27631230, 15132737925) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_283_88_45 : statsWU 283 88 45 = (486000, 79119450, 27749700, 15294918150) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_284_88_45 : statsWU 284 88 45 = (488025, 79694550, 27868170, 15458246550) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_285_88_45 : statsWU 285 88 45 = (490050, 80271675, 27986640, 15622727175) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_286_88_45 : statsWU 286 88 45 = (492075, 80850825, 28105110, 15788364075) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_287_88_45 : statsWU 287 88 45 = (494100, 81432000, 28223580, 15955161300) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_288_88_45 : statsWU 288 88 45 = (496125, 82015200, 28342050, 16123122900) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_289_88_45 : statsWU 289 88 45 = (498150, 82600425, 28460520, 16292252925) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_290_88_45 : statsWU 290 88 45 = (500175, 83187675, 28578990, 16462555425) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_291_88_45 : statsWU 291 88 45 = (502200, 83776950, 28697460, 16634034450) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_316_88_45 : statsWU 316 88 45 = (552825, 99166950, 31659210, 21315226950) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_317_88_45 : statsWU 317 88 45 = (554850, 99808875, 31777680, 21518717175) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_318_88_45 : statsWU 318 88 45 = (556875, 100452825, 31896150, 21723493275) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_319_88_45 : statsWU 319 88 45 = (558900, 101098800, 32014620, 21929559300) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_320_88_45 : statsWU 320 88 45 = (560925, 101746800, 32133090, 22136919300) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)

def baseRank_106_50 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2906 5861 8870) (quad 14776 20782 26889 35885)) (n (quad 45026 54315 66480 78834) (quad 91379 106785 122421 138288))) (n (n (quad 156998 175976 195222 217290) (quad 239661 262334 287805 313611)) (n (quad 339750 368660 397934 427569) (quad 459945 492711 525863 561723)))) (n (n (n (quad 597996 634677 674030 713816) (quad 754029 796875 840171 883910)) (n (quad 930240 977034 1024284 1074080) (quad 1124351 1175088 1228323 1282041))) (n (n (quad 1336232 1392870 1449996 1507599) (quad 1567596 1628084 1689053 1752361)) (n (quad 1816164 1880449 1947020 2014086) (quad 2081638 2151418 2221697 2292460))))) (n (n (n (n (quad 2365398 2438833 2512756 2588795) (quad 2665335 2742361 2821450 2901038)) (n (quad 2981116 3063198 3145783 3228856) (quad 3313880 3399405 3485422 3573331))) (n (n (quad 3661745 3750649 3841392 3932638) (quad 4024378 4117898 4211925 4306444)) (n (quad 4402690 4499441 4596688 4695603) (quad 4795027 4894945 4996478 5098518)))) (n (n (n (quad 5201056 5305150 5409755 5514856) (quad 5621460 5728573 5836186 5945243)) (n (quad 6054813 6164881 6276340 6388310) (quad 6500782 6614586 6728905 6843724))) (n (n (quad 6959822 7076433 7193548 7311883) (quad 7430735 7550089 7670610 7791646)) (n (quad 7913188 8035838 8159007 8282680) (quad 8407408 8532653 8658406 8785155)))))) (n (n (n (n (n (quad 8912425 9040201 9168920 9298158) (quad 9427906 9558538 9689693 9821356)) (n (quad 9953850 10086865 10220392 10354691) (quad 10489515 10624849 10760902 10897478))) (n (n (quad 11034568 11172318 11310595 11449384) (quad 11588780 11728701 11869138 12010123)) (n (quad 12151637 12293665 12436188 12579239) (quad 12722751 12866757 13011239 13156181)))) (n (n (n (quad 13301565 13447425 13593693 13740403) (quad 13887538 14035081 14183016 14331327)) (n (quad 14479998 14629014 14778360 14928021) (quad 15077983 15228232 15378754 15529536))) (n (n (quad 15680565 15831828 15983313 16135008) (quad 16286901 16438981 16591237 16743658)) (n (quad 16896234 17048955 17201811 17354793) (quad 17507892 17661099 17814406 17967805))))) (n (n (n (n (quad 18121288 18274848 18428478 18582171) (quad 18735921 18889722 19043568 19197454)) (n (quad 19351375 19505326 19659303 19813302) (quad 19967319 20121351 20275395 20429448))) (n (n (quad 20583508 20737573 20891641 21045711) (quad 21199782 21353853 21507924 21661995)) (n (quad 21816066 21970137 22124208 22278279) (quad 22432350 22586421 22740492 22894563)))) (quadraticTree 5 23048634 154071 0)))) (quadraticTree 8 27978906 154071 0)) (quadraticTree 9 67421082 154071 0))
def tailRank_106_50 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122264 131496 141238 151509)) (n (quad 162325 173705 185665 198225) (quad 211400 225211 239673 254807))))) (n (n (n (n (quad 270628 287157 304409 322405) (quad 341160 360695 381025 402171)) (n (quad 424148 446977 470673 495257) (quad 520744 547155 574505 602815))) (n (n (quad 632100 662381 693673 725997) (quad 759368 793807 829329 865955)) (n (quad 903700 942585 982625 1023841) (quad 1066248 1109867 1154713 1200807)))) (n (n (n (quad 1248164 1296805 1346745 1398005) (quad 1450600 1504551 1559873 1616587)) (n (quad 1674708 1734257 1795249 1857705) (quad 1921640 1987075 2054025 2122511))) (n (n (quad 2192548 2264157 2337353 2412157) (quad 2488584 2566655 2646385 2727795)) (n (quad 2810900 2895721 2982273 3070577) (quad 3160648 3252507 3346169 3441655)))))) (n (n (n (n (n (quad 3538980 3638165 3739225 3842181) (quad 3947048 4053847 4162593 4273307)) (n (quad 4386004 4500705 4617425 4736185) (quad 4857000 4979891 5104873 5231967))) (n (n (quad 5361188 5492557 5626089 5761805) (quad 5899720 6039855 6182225 6326851)) (n (quad 6473748 6622937 6774433 6928256) (quad 7084422 7242950 7403856 7567159)))) (n (n (n (quad 7732875 7901022 8071617 8244677) (quad 8420219 8598260 8778816 8961903)) (n (quad 9147537 9335733 9526506 9719871) (quad 9915842 10114433 10315658 10519530))) (n (n (quad 10726062 10935267 11147157 11361744) (quad 11579040 11799056 12021803 12247292)) (n (quad 12475533 12706536 12940311 13176867) (quad 13416213 13658358 13903310 14151077))))) (n (n (n (n (quad 14401667 14655087 14911344 15170445) (quad 15432396 15697203 15964872 16235408)) (n (quad 16508816 16785101 17064267 17346318) (quad 17631258 17919090 18209817 18503442))) (n (n (quad 18799967 19099394 19401725 19706961) (quad 20015103 20326152 20640108 20956971)) (n (quad 21276741 21599418 21925002 22253493) (quad 22584891 22919196 23256408 23596527)))) (quadraticTree 5 23939553 345933 2907)))) (quadraticTree 8 36451281 438957 2907)) (quadraticTree 9 243708753 1183149 2907))
theorem rank_eq_106_50 : buildWUTables 106 50 = (baseRank_106_50, tailRank_106_50) := by
  decide +kernel
private theorem baseStats_106_50 : tailBase 106 50 = (154071, 11463270, 9429560, 923234130) := by decide +kernel
private theorem plateStats_106_50 : tailPlate 106 50 = (2907, 204646) := by decide +kernel
theorem groupStats_292_106_50 : statsWU 292 106 50 = (697680, 119641461, 47698362, 24034770765) :=
  statsWU_of_cached (by decide) baseStats_106_50 plateStats_106_50 (by decide +kernel)
theorem groupStats_338_106_50 : statsWU 338 106 50 = (831402, 161830752, 57112078, 37369060578) :=
  statsWU_of_cached (by decide) baseStats_106_50 plateStats_106_50 (by decide +kernel)
theorem groupStats_376_106_50 : statsWU 376 106 50 = (941868, 201322347, 64888626, 51500589327) :=
  statsWU_of_cached (by decide) baseStats_106_50 plateStats_106_50 (by decide +kernel)
theorem groupStats_377_106_50 : statsWU 377 106 50 = (944775, 202418286, 65093272, 51913758330) :=
  statsWU_of_cached (by decide) baseStats_106_50 plateStats_106_50 (by decide +kernel)

def baseRank_107_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2969 5990 9063) (quad 15101 21240 27480 36678)) (n (quad 46023 55515 67955 80585) (quad 93405 109160 125145 141360))) (n (n (quad 160494 179895 199563 222131) (quad 245000 268170 294218 320598)) (n (quad 347310 376875 406800 437085) (quad 470195 503690 537570 574244)))) (n (n (n (quad 611325 648813 689061 729735) (quad 770835 814658 858923 903630)) (n (quad 951020 998865 1047165 1098105) (quad 1149510 1201380 1255844 1310780))) (n (n (quad 1366188 1424141 1482570 1541475) (quad 1602873 1664748 1727100 1791891)) (n (quad 1857158 1922903 1991032 2059637) (quad 2128720 2200133 2272021 2344388))))) (n (n (n (n (quad 2419030 2494147 2569743 2647560) (quad 2725851 2804622 2885559 2966970)) (n (quad 3048861 3132864 3217340 3302297) (quad 3389311 3476798 3564766 3654737))) (n (n (quad 3745180 3836105 3928978 4022323) (quad 4116150 4211871 4308063 4404738)) (n (quad 4503252 4602237 4701705 4802958) (quad 4904681 5006888 5110825 5215232)))) (n (n (n (quad 5320123 5426690 5533726 5641247) (quad 5750389 5860000 5970096 6081759)) (n (quad 6193890 6306507 6420636 6535233) (quad 6650316 6766857 6883865 7001360))) (n (n (quad 7120258 7239623 7359475 7480676) (quad 7602343 7724498 7847947 7971862)) (n (quad 8096265 8221908 8348016 8474613) (quad 8602395 8730642 8859378 8989245)))))) (n (n (n (n (n (quad 9119576 9250397 9382294 9514655) (quad 9647506 9781379 9915715 10050542)) (n (quad 10186336 10322593 10459341 10597002) (quad 10735125 10873740 11013213 11153148))) (n (n (quad 11293575 11434806 11576498 11718683) (quad 11861617 12005012 12148900 12293483)) (n (quad 12438526 12584063 12730240 12876877) (quad 13024008 13171725 13319901 13468572)))) (n (n (n (quad 13617774 13767435 13917591 14068224) (quad 14219316 14370850 14522809 14675176)) (n (quad 14827935 14981070 15134565 15288405) (quad 15442575 15597060 15751846 15906919))) (n (n (quad 16062265 16217871 16373724 16529811) (quad 16686120 16842639 16999356 17156260)) (n (quad 17313340 17470585 17627985 17785530) (quad 17943210 18101016 18258939 18416970))))) (n (n (n (n (quad 18575101 18733324 18891631 19050015) (quad 19208469 19366986 19525560 19684185)) (n (quad 19842855 20001565 20160310 20319085) (quad 20477886 20636709 20795550 20954406))) (n (n (quad 21113274 21272151 21431035 21589924) (quad 21748816 21907710 22066605 22225500)) (n (quad 22384395 22543290 22702185 22861080) (quad 23019975 23178870 23337765 23496660)))) (quadraticTree 5 23655555 158895 0)))) (quadraticTree 8 28740195 158895 0)) (quadraticTree 9 69417315 158895 0))
def tailRank_107_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151524)) (n (quad 162352 173747 185728 198313) (quad 211520 225367 239873 255055))))) (n (n (n (n (quad 270932 287522 304843 322913) (quad 341751 361374 381801 403050)) (n (quad 425139 448086 471910 496628) (quad 522259 548821 576332 604810))) (n (n (quad 634274 664741 696230 728759) (quad 762346 797009 832767 869637)) (n (quad 907638 946788 987105 1028607) (quad 1071313 1115240 1160407 1206832)))) (n (n (n (quad 1254533 1303528 1353836 1405474) (quad 1458461 1512815 1568554 1625696)) (n (quad 1684260 1744263 1805724 1868661) (quad 1933092 1999035 2066509 2135531))) (n (n (quad 2206120 2278294 2352071 2427469) (quad 2504507 2583202 2663573 2745638)) (n (quad 2829415 2914922 3002178 3091200) (quad 3182007 3274617 3369048 3465318)))))) (n (n (n (n (n (quad 3563446 3663449 3765346 3869155) (quad 3974894 4082581 4192235 4303873)) (n (quad 4417514 4533176 4650877 4770635) (quad 4892469 5016396 5142435 5270604))) (n (n (quad 5400921 5533404 5668072 5804942) (quad 5944033 6085363 6228950 6374812)) (n (quad 6522968 6673435 6826232 6981377) (quad 7138888 7298783 7461081 7625799)))) (n (n (n (quad 7792956 7962570 8134659 8309241) (quad 8486334 8665955 8848121 9032849)) (n (quad 9220155 9410055 9602565 9797700) (quad 9995475 10195905 10399004 10604786))) (n (n (quad 10813265 11024454 11238366 11455014) (quad 11674410 11896566 12121494 12349205)) (n (quad 12579710 12813020 13049145 13288095) (quad 13529880 13774509 14021991 14272335))))) (n (n (n (n (quad 14525549 14781641 15040619 15302490) (quad 15567261 15834939 16105530 16379040)) (n (quad 16655475 16934840 17217140 17502380) (quad 17790564 18081696 18375780 18672819))) (n (n (quad 18972816 19275774 19581695 19890581) (quad 20202434 20517255 20835045 21155805)) (n (quad 21479535 21806235 22135905 22468545) (quad 22804155 23142735 23484285 23828805)))) (quadraticTree 5 24176295 350460 2970)))) (quadraticTree 8 36864135 445500 2970)) (quadraticTree 9 247852935 1205820 2970))
theorem rank_eq_107_53 : buildWUTables 107 53 = (baseRank_107_53, tailRank_107_53) := by
  decide +kernel
private theorem baseStats_107_53 : tailBase 107 53 = (158895, 11936925, 9838125, 970563825) := by decide +kernel
private theorem plateStats_107_53 : tailPlate 107 53 = (2970, 211365) := by decide +kernel
theorem groupStats_288_107_53 : statsWU 288 107 53 = (699435, 118693575, 48306555, 23547027735) :=
  statsWU_of_cached (by decide) baseStats_107_53 plateStats_107_53 (by decide +kernel)
theorem groupStats_289_107_53 : statsWU 289 107 53 = (702405, 119551905, 48517920, 23795085105) :=
  statsWU_of_cached (by decide) baseStats_107_53 plateStats_107_53 (by decide +kernel)
theorem groupStats_290_107_53 : statsWU 290 107 53 = (705375, 120413205, 48729285, 24044862105) :=
  statsWU_of_cached (by decide) baseStats_107_53 plateStats_107_53 (by decide +kernel)
theorem groupStats_291_107_53 : statsWU 291 107 53 = (708345, 121277475, 48940650, 24296364675) :=
  statsWU_of_cached (by decide) baseStats_107_53 plateStats_107_53 (by decide +kernel)
theorem groupStats_292_107_53 : statsWU 292 107 53 = (711315, 122144715, 49152015, 24549598755) :=
  statsWU_of_cached (by decide) baseStats_107_53 plateStats_107_53 (by decide +kernel)
theorem groupStats_293_107_53 : statsWU 293 107 53 = (714285, 123014925, 49363380, 24804570285) :=
  statsWU_of_cached (by decide) baseStats_107_53 plateStats_107_53 (by decide +kernel)
theorem groupStats_331_107_53 : statsWU 331 107 53 = (827145, 158283675, 57395250, 35839626075) :=
  statsWU_of_cached (by decide) baseStats_107_53 plateStats_107_53 (by decide +kernel)
theorem groupStats_333_107_53 : statsWU 333 107 53 = (833085, 160258725, 57817980, 36496331685) :=
  statsWU_of_cached (by decide) baseStats_107_53 plateStats_107_53 (by decide +kernel)

def baseRank_108_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3024 6101 9230) (quad 15379 21631 27984 37350)) (n (quad 46866 56529 69195 82055) (quad 95105 111145 127420 143925))) (n (n (quad 163404 183156 203175 226149) (quad 249431 273014 299530 326386)) (n (quad 353574 383670 414135 444960) (quad 478665 512765 547250 584584)))) (n (n (n (quad 622336 660495 701469 742881) (quad 784719 829335 874406 919919)) (n (quad 968170 1016890 1066065 1117935) (quad 1170285 1223100 1278564 1334516))) (n (n (quad 1390940 1449964 1509481 1569474) (quad 1632015 1695051 1758564 1824570)) (n (quad 1891071 1958049 2027465 2097376) (quad 2167764 2240535 2313801 2387544))))) (n (n (n (n (quad 2463615 2540181 2617224 2696540) (quad 2776351 2856639 2939145 3022146)) (n (quad 3105624 3191265 3277401 3364014) (quad 3452735 3541951 3631644 3723390))) (n (n (quad 3815631 3908349 4003065 4098276) (quad 4193964 4291595 4389721 4488324)) (n (quad 4588815 4689801 4791264 4894560) (quad 4998351 5102619 5208665 5315206)))) (n (n (n (quad 5422224 5530965 5640201 5749914) (quad 5861295 5973171 6085524 6199490)) (n (quad 6313951 6428889 6545385 6662376) (quad 6779844 6898815 7018281 7138224))) (n (n (quad 7259615 7381501 7503864 7627620) (quad 7751871 7876599 8002665 8129226)) (n (quad 8256264 8384585 8513401 8642694) (quad 8773215 8904231 9035724 9168390)))))) (n (n (n (n (n (quad 9301551 9435189 9569945 9705196) (quad 9840924 9977715 10115001 10252764)) (n (quad 10391535 10530801 10670544 10811240) (quad 10952431 11094099 11236665 11379726))) (n (n (quad 11523264 11667645 11812521 11957874) (quad 12104015 12250651 12397764 12545610)) (n (quad 12693951 12842769 12992265 13142256) (quad 13292724 13443815 13595401 13747464)))) (n (n (n (quad 13900095 14053221 14206824 14360940) (quad 14515551 14670639 14826186 14982175)) (n (quad 15138589 15295411 15452625 15610215) (quad 15768165 15926460 16085085 16244025))) (n (n (quad 16403266 16562794 16722595 16882656) (quad 17042964 17203506 17364270 17525244)) (n (quad 17686416 17847775 18009310 18171010) (quad 18332865 18494865 18657000 18819261))))) (n (n (n (n (quad 18981639 19144125 19306711 19469389) (quad 19632151 19794990 19957899 20120871)) (n (quad 20283900 20446980 20610105 20773270) (quad 20936470 21099700 21262956 21426234))) (n (n (quad 21589530 21752841 21916164 22079496) (quad 22242835 22406179 22569526 22732875)) (n (quad 22896225 23059575 23222925 23386275) (quad 23549625 23712975 23876325 24039675)))) (quadraticTree 5 24203025 163350 0)))) (quadraticTree 8 29430225 163350 0)) (quadraticTree 9 71247825 163350 0))
def tailRank_108_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162354 173751 185735 198324) (quad 211536 225390 239904 255096))))) (n (n (n (n (quad 270985 287589 304926 323015) (quad 341874 361521 381975 403254)) (n (quad 425376 448360 472224 496986) (quad 522665 549279 576846 605385))) (n (n (quad 634914 665451 697015 729624) (quad 763296 798050 833904 870876)) (n (quad 908985 948249 988686 1030315) (quad 1073154 1117221 1162535 1209114)))) (n (n (n (quad 1256976 1306140 1356624 1408446) (quad 1461625 1516179 1572126 1629485)) (n (quad 1688274 1748511 1810215 1873404) (quad 1938096 2004310 2072064 2141376))) (n (n (quad 2212265 2284749 2358846 2434575) (quad 2511954 2591001 2671735 2754174)) (n (quad 2838336 2924240 3011904 3101346) (quad 3192585 3285639 3380526 3477265)))))) (n (n (n (n (n (quad 3575874 3676371 3778775 3883104) (quad 3989376 4097610 4207824 4320036)) (n (quad 4434265 4550529 4668846 4789235) (quad 4911714 5036301 5163015 5291874))) (n (n (quad 5422896 5556100 5691504 5829126) (quad 5968985 6111099 6255486 6402165)) (n (quad 6551154 6702471 6856135 7012164) (quad 7170576 7331390 7494624 7660296)))) (n (n (n (quad 7828425 7999029 8172126 8347735) (quad 8525874 8706561 8889814 9075650)) (n (quad 9264086 9455139 9648825 9845160) (quad 10044160 10245840 10450215 10657300))) (n (n (quad 10867109 11079656 11294955 11513019) (quad 11733861 11957494 12183930 12413181)) (n (quad 12645259 12880175 13117940 13358565) (quad 13602060 13848435 14097700 14349864))))) (n (n (n (n (quad 14604936 14862925 15123839 15387686) (quad 15654474 15924210 16196901 16472554)) (n (quad 16751175 17032770 17317345 17604905) (quad 17895455 18189000 18485544 18785091))) (n (n (quad 19087645 19393209 19701786 20013379) (quad 20327990 20645621 20966274 21289950)) (n (quad 21616650 21946375 22279125 22614900) (quad 22953700 23295525 23640375 23988250)))) (quadraticTree 5 24339150 353925 3025)))) (quadraticTree 8 37165150 450725 3025)) (quadraticTree 9 251286750 1225125 3025))
theorem rank_eq_108_56 : buildWUTables 108 56 = (baseRank_108_56, tailRank_108_56) := by
  decide +kernel
private theorem baseStats_108_56 : tailBase 108 56 = (163350, 12387375, 10209870, 1016663175) := by decide +kernel
private theorem plateStats_108_56 : tailPlate 108 56 = (3025, 217305) := by decide +kernel
theorem groupStats_301_108_56 : statsWU 301 108 56 = (750200, 132398200, 52367040, 27399385200) :=
  statsWU_of_cached (by decide) baseStats_108_56 plateStats_108_56 (by decide +kernel)
theorem groupStats_302_108_56 : statsWU 302 108 56 = (753225, 133311750, 52584345, 27675277300) :=
  statsWU_of_cached (by decide) baseStats_108_56 plateStats_108_56 (by decide +kernel)

def baseRank_166_83 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 7055 14192 21410) (quad 35679 50109 64698 86331)) (n (quad 108201 130305 159443 188891) (quad 218645 255420 292575 330105))) (n (n (quad 374640 419622 465045 517454) (quad 570374 623798 684186 745146)) (n (quad 806670 875133 944226 1013940) (quad 1090565 1167875 1245860 1330725)))) (n (n (n (quad 1416327 1502655 1595829 1689789) (quad 1784523 1886066 1988441 2091635)) (n (quad 2201598 2312436 2424135 2542560) (quad 2661900 2782140 2909060 3036932))) (n (n (quad 3165740 3301179 3437604 3574998) (quad 3718971 3863961 4009950 4162463)) (n (quad 4316021 4470605 4631655 4793775) (quad 4956945 5126520 5297187 5468925))))) (n (n (n (n (quad 5647004 5826194 6006473 6193026) (quad 6380706 6569490 6764478 6960606)) (n (quad 7157850 7361225 7565750 7771400) (quad 7983105 8195967 8409960 8629929))) (n (n (quad 8851059 9073323 9301481 9530801) (quad 9761255 9997519 10234945 10473505)) (n (quad 10717791 10963239 11209821 11462045) (quad 11715431 11969951 12230029 12491269)))) (n (n (n (quad 12753643 13021491 13290501 13560645) (quad 13836179 14112875 14390705 14673841)) (n (quad 14958139 15243571 15534225 15826041) (quad 16118991 16417079 16716329 17016713))) (n (n (quad 17322151 17628751 17936485 18249189) (quad 18563055 18878055 19197941 19518989)) (n (quad 19841171 20168155 20496301 20825581) (quad 21159579 21494739 21831033 22171961)))))) (n (n (n (n (n (quad 22514051 22857275 23205049 23553985) (quad 23904055 24258591 24614289 24971121)) (n (quad 25332335 25694711 26058221 26426029) (quad 26794999 27165103 27539421 27914901))) (n (n (quad 28291515 28672259 29054165 29437205) (quad 29824291 30212539 30601921 30995265)) (n (quad 31389771 31785411 32184929 32585609) (quad 32987423 33393031 33799801 34207705)))) (n (n (n (quad 34619319 35032095 35446005 35863541) (quad 36282239 36702071 37125445 37549981)) (n (quad 37975651 38404779 38835069 39266493) (quad 39701291 40137251 40574345 41014729))) (n (n (quad 41456275 41898955 42344841 42791889) (quad 43240071 43691375 44143841 44597441)) (n (quad 45054079 45511879 45970813 46432701) (quad 46895751 47359935 47826989 48295205))))) (n (n (n (n (quad 48764555 49236691 49709989 50184421) (quad 50661555 51139851 51619281 52101329)) (n (quad 52584539 53068883 53555761 54043801) (quad 54532975 55024599 55517385 56011305))) (n (n (quad 56507591 57005039 57503621 58004485) (quad 58506511 59009671 59515029 60021549)) (n (quad 60529203 61038971 61549901 62061965) (quad 62576059 63091315 63607705 64126041)))) (n (n (n (quad 64645539 65166171 65688665 66212321) (quad 66737111 67263679 67791409 68320273)) (n (quad 68850831 69382551 69915405 70449869) (quad 70985495 71522255 72060541 72599989))) (n (n (quad 73140571 73682595 74225781 74770101) (quad 75315779 75862619 76410593 76959841)) (n (quad 77510251 78061795 78614529 79168425) (quad 79723455 80279592 80836809 81395079))))))) (n (n (n (n (n (n (quad 81954376 82514674 83075947 83638170) (quad 84201318 84765366 85330290 85896066)) (n (quad 86462670 87030079 87598270 88167220) (quad 88736907 89307309 89878404 90450171))) (n (n (quad 91022589 91595637 92169295 92743543) (quad 93318361 93893730 94469631 95046045)) (n (quad 95622954 96200340 96778185 97356472) (quad 97935184 98514304 99093816 99673704)))) (n (n (n (quad 100253952 100834545 101415468 101996706) (quad 102578245 103160071 103742170 104324529)) (n (quad 104907135 105489975 106073037 106656309) (quad 107239779 107823436 108407269 108991267))) (n (n (quad 109575420 110159718 110744151 111328710) (quad 111913386 112498170 113083054 113668030)) (n (quad 114253090 114838227 115423434 116008704) (quad 116594031 117179409 117764832 118350295))))) (n (n (n (n (quad 118935793 119521321 120106875 120692451) (quad 121278045 121863654 122449275 123034905)) (n (quad 123620542 124206184 124791829 125377476) (quad 125963124 126548772 127134420 127720068))) (quadraticTree 4 128305716 585648 0)) (quadraticTree 5 137676084 585648 0))) (quadraticTree 7 156416820 585648 0))) (quadraticTree 9 231379764 585648 0))
def tailRank_166_83 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287914 305371 323610) (quad 342654 362526 383250 404850)) (n (quad 427350 450775 475150 500500) (quad 526851 554229 582660 612171))) (n (n (quad 642789 674541 707455 741559) (quad 776881 813449 851291 890435)) (n (quad 930909 972741 1015959 1060591) (quad 1106665 1154209 1203251 1253819)))) (n (n (n (quad 1305941 1359645 1414959 1471911) (quad 1530529 1590841 1652875 1716659)) (n (quad 1782221 1849589 1918791 1989855) (quad 2062809 2137681 2214499 2293291))) (n (n (quad 2374085 2456909 2541791 2628759) (quad 2717841 2809065 2902459 2998051)) (n (quad 3095869 3195941 3298295 3402959) (quad 3509961 3619329 3731091 3845275)))))) (n (n (n (n (n (quad 3961909 4081021 4202639 4326791) (quad 4453505 4582809 4714731 4849299)) (n (quad 4986541 5126485 5269159 5414591) (quad 5562809 5713841 5867715 6024459))) (n (n (quad 6184101 6346669 6512191 6680695) (quad 6852209 7026761 7204379 7385091)) (n (quad 7568925 7755909 7946071 8139439) (quad 8336041 8535905 8739059 8945531)))) (n (n (n (quad 9155349 9368541 9585135 9805159) (quad 10028641 10255609 10486091 10720115)) (n (quad 10957709 11198901 11443719 11692191) (quad 11944345 12200209 12459811 12723179))) (n (n (quad 12990341 13261325 13536159 13814871) (quad 14097489 14384041 14674555 14969059)) (n (quad 15267581 15570149 15876791 16187535) (quad 16502409 16821441 17144659 17472091))))) (n (n (n (n (quad 17803765 18139709 18479951 18824519) (quad 19173441 19526745 19884459 20246611)) (n (quad 20613229 20984341 21359975 21740159) (quad 22124921 22514289 22908291 23306955))) (n (n (quad 23710309 24118381 24531199 24948791) (quad 25371185 25798409 26230491 26667459)) (n (quad 27109341 27556165 28007959 28464751) (quad 28926569 29393441 29865395 30342459)))) (n (n (n (quad 30824661 31312029 31804591 32302375) (quad 32805409 33313721 33827339 34346291)) (n (quad 34870605 35400309 35935431 36475999) (quad 37022041 37573585 38130659 38693291))) (n (n (quad 39261509 39835341 40414815 40999959) (quad 41590801 42187369 42789691 43397795)) (n (quad 44011709 44631461 45257079 45888591) (quad 46526025 47169408 47818767 48474129))))))) (n (n (n (n (n (n (quad 49135520 49802966 50476493 51156126) (quad 51841890 52533810 53231910 53936214)) (n (quad 54646746 55363529 56086586 56815940) (quad 57551613 58293627 59042004 59796765))) (n (n (quad 60557931 61325523 62099561 62880065) (quad 63667055 64460550 65260569 66067131)) (n (quad 66880254 67699956 68526255 69359168) (quad 70198712 71044904 71897760 72757296)))) (n (n (n (quad 73623528 74496471 75376140 76262550) (quad 77155715 78055649 78962366 79875879)) (n (quad 80796201 81723345 82657323 83598147) (quad 84545829 85500380 86461811 87430133))) (n (n (quad 88405356 89387490 90376545 91372530) (quad 92375454 93385326 94402154 95425946)) (n (quad 96456710 97494453 98539182 99590904) (quad 100649625 101715351 102788088 103867841))))) (n (n (n (n (quad 104954615 106048415 107149245 108257109) (quad 109372011 110493954 111622941 112758975)) (n (quad 113902058 115052192 116209379 117373620) (quad 118544916 119723268 120908676 122101140))) (quadraticTree 4 123300660 1206576 7056)) (quadraticTree 5 143452596 1319472 7056))) (quadraticTree 7 189175476 1545264 7056))) (quadraticTree 9 444320436 2448432 7056))
theorem rank_eq_166_83 : buildWUTables 166 83 = (baseRank_166_83, tailRank_166_83) := by
  decide +kernel
private theorem baseStats_166_83 : tailBase 166 83 = (585648, 68472012, 56418586, 8656609500) := by decide +kernel
private theorem plateStats_166_83 : tailPlate 166 83 = (7056, 779702) := by decide +kernel
theorem groupStats_530_166_83 : statsWU 530 166 83 = (3161088, 964725132, 341009816, 349145230140) :=
  statsWU_of_cached (by decide) baseStats_166_83 plateStats_166_83 (by decide +kernel)

end Koala7000.Anchor25QCert
