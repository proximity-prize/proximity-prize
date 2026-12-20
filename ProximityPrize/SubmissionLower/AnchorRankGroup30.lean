import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_49_23 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 647 1316 2009) (quad 3343 4720 6141 8195)) (n (quad 10310 12486 15284 18158) (quad 21107 24664 28309 32040))) (n (n (quad 36362 40781 45294 50378) (quad 55565 60851 66685 72625)) (n (quad 78666 85230 91901 98675) (quad 105945 113324 120805 128757)))) (n (n (n (quad 136817 144981 153588 162305) (quad 171125 180363 189710 199162)) (n (quad 209004 218957 229014 239436) (quad 249968 260606 271581 282668))) (n (n (quad 293860 305364 316979 328701) (quad 340707 352826 365051 377535)) (n (quad 390131 402835 415770 428819) (quad 441975 455337 468812 482396))))) (n (n (n (n (quad 496158 510035 524020 538158) (quad 552410 566772 581259 595862)) (n (quad 610574 625386 640314 655326) (quad 670438 685642 700930 716295))) (n (n (quad 731730 747228 762783 778389) (quad 794040 809731 825457 841213)) (n (quad 856995 872799 888621 904458) (quad 920307 936165 952030 967900)))) (n (n (n (quad 983773 999648 1015524 1031400) (quad 1047276 1063152 1079028 1094904)) (n (quad 1110780 1126656 1142532 1158408) (quad 1174284 1190160 1206036 1221912))) (quadraticTree 4 1237788 15876 0)))) (quadraticTree 7 1491804 15876 0)) (quadraticTree 8 3523932 15876 0)) (quadraticTree 9 7588188 15876 0))
def tailRank_49_23 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7874 9087 10432) (quad 11919 13555 15350 17311)))) (n (n (n (quad 19448 21768 24281 26994) (quad 29917 33057 36424 40025)) (n (quad 43870 47966 52323 56948) (quad 61851 67039 72522 78307))) (n (n (quad 84404 90820 97565 104646) (quad 112073 119853 127996 136509)) (n (quad 145402 154682 164359 174440) (quad 184935 195851 207198 218983))))) (n (n (n (n (quad 231216 243904 257057 270682) (quad 284789 299385 314480 330081)) (n (quad 346198 362838 380010 397722) (quad 415982 434798 454178 474129))) (n (n (quad 494658 515772 537477 559779) (quad 582684 606197 630323 655067)) (n (quad 680433 706425 733047 760302) (quad 788193 816723 845894 875708)))) (n (n (n (quad 906167 937272 969024 1001424) (quad 1034472 1068168 1102512 1137504)) (n (quad 1173144 1209432 1246368 1283952) (quad 1322184 1361064 1400592 1440768))) (quadraticTree 4 1481592 41472 648)))) (quadraticTree 7 2222904 51840 648)) (quadraticTree 8 14125368 134784 648)) (quadraticTree 9 69780792 300672 648))
theorem rank_eq_49_23 : buildWUTables 49 23 = (baseRank_49_23, tailRank_49_23) := by
  decide +kernel
private theorem baseStats_49_23 : tailBase 49 23 = (15876, 540324, 444824, 19966176) := by decide +kernel
private theorem plateStats_49_23 : tailPlate 49 23 = (648, 21028) := by decide +kernel
theorem groupStats_185_49_23 : statsWU 185 49 23 = (104652, 10927116, 3325660, 1374066504) :=
  statsWU_of_cached (by decide) baseStats_49_23 plateStats_49_23 (by decide +kernel)
theorem groupStats_187_49_23 : statsWU 187 49 23 = (105948, 11168820, 3367716, 1419144624) :=
  statsWU_of_cached (by decide) baseStats_49_23 plateStats_49_23 (by decide +kernel)
theorem groupStats_188_49_23 : statsWU 188 49 23 = (106596, 11290644, 3388744, 1442047536) :=
  statsWU_of_cached (by decide) baseStats_49_23 plateStats_49_23 (by decide +kernel)
theorem groupStats_189_49_23 : statsWU 189 49 23 = (107244, 11413116, 3409772, 1465194744) :=
  statsWU_of_cached (by decide) baseStats_49_23 plateStats_49_23 (by decide +kernel)
theorem groupStats_190_49_23 : statsWU 190 49 23 = (107892, 11536236, 3430800, 1488587544) :=
  statsWU_of_cached (by decide) baseStats_49_23 plateStats_49_23 (by decide +kernel)

def baseRank_68_31 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1215 2460 3740) (quad 6226 8774 11385 15194)) (n (quad 19091 23079 28252 33538) (quad 38939 45510 52216 59058))) (n (n (quad 67052 75200 83502 92935) (quad 102538 112310 123189 134251)) (n (quad 145494 157817 170333 183039) (quad 196795 210751 224903 240072)))) (n (n (n (quad 255445 271018 287573 304336) (quad 321301 339214 357336 375664)) (n (quad 394902 414353 434009 454541) (quad 475284 496236 518024 540027))) (n (n (quad 562237 585249 608474 631910) (quad 656108 680523 705147 730499)) (n (quad 756066 781846 808314 835001) (quad 861899 889451 917220 945204))))) (n (n (n (n (quad 973802 1002621 1031653 1061265) (quad 1091096 1121144 1151732 1182543)) (n (quad 1213569 1245101 1276854 1308826) (quad 1341264 1373927 1406807 1440119))) (n (n (quad 1473654 1507410 1541558 1575933) (quad 1610527 1645479 1680656 1716056)) (n (quad 1751774 1787721 1823889 1860341) (quad 1897020 1933924 1971072 2008451)))) (n (n (n (quad 2046053 2083865 2121907 2160138) (quad 2198578 2237215 2276040 2315041)) (n (quad 2354239 2393592 2433121 2472815) (quad 2512664 2552658 2592787 2633042))) (n (n (quad 2673414 2713894 2754474 2795146) (quad 2835902 2876735 2917638 2958604)) (n (quad 2999627 3040701 3081820 3122979) (quad 3164173 3205397 3246647 3287919)))))) (n (n (n (n (n (quad 3329209 3370514 3411831 3453157) (quad 3494490 3535828 3577169 3618512)) (n (quad 3659856 3701200 3742544 3783888) (quad 3825232 3866576 3907920 3949264))) (quadraticTree 4 3990608 41344 0)) (quadraticTree 5 4652112 41344 0)) (quadraticTree 6 5975120 41344 0))) (quadraticTree 8 8621136 41344 0)) (quadraticTree 9 19205200 41344 0))
def tailRank_68_31 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21944 24528 27331) (quad 30365 33640 37169 40961)) (n (quad 45030 49385 54040 59004) (quad 64292 69912 75879 82202))) (n (n (quad 88895 95967 103433 111301) (quad 119586 128297 137448 147048)) (n (quad 157112 167648 178671 190190) (quad 202219 214767 227849 241473))))) (n (n (n (n (quad 255654 270401 285728 301644) (quad 318164 335296 353055 371450)) (n (quad 390495 410199 430577 451637) (quad 473394 495857 519040 542952))) (n (n (quad 567608 593016 619191 646142) (quad 673883 702423 731777 761953)) (n (quad 792966 824825 857544 891132) (quad 925604 960968 997239 1034426)))) (n (n (n (quad 1072543 1111599 1151608 1192579) (quad 1234525 1277456 1321384 1366319)) (n (quad 1412273 1459256 1507279 1556353) (quad 1606488 1657694 1709981 1763358))) (n (n (quad 1817834 1873418 1930118 1987942) (quad 2046898 2106993 2168234 2230628)) (n (quad 2294181 2358899 2424788 2491853) (quad 2560099 2629531 2700153 2771969)))))) (n (n (n (n (n (quad 2844983 2919198 2994617 3071243) (quad 3149078 3228124 3308383 3389856)) (n (quad 3472544 3556448 3641568 3727904) (quad 3815456 3904224 3994208 4085408))) (quadraticTree 4 4177824 93632 1216)) (quadraticTree 5 5821856 113088 1216)) (quadraticTree 6 10043808 152000 1216))) (quadraticTree 8 22223264 229824 1216)) (quadraticTree 9 120748448 541120 1216))
theorem rank_eq_68_31 : buildWUTables 68 31 = (baseRank_68_31, tailRank_68_31) := by
  decide +kernel
private theorem baseStats_68_31 : tailBase 68 31 = (41344, 1962928, 1611136, 101045648) := by decide +kernel
private theorem plateStats_68_31 : tailPlate 68 31 = (1216, 54736) := by decide +kernel
theorem groupStats_145_68_31 : statsWU 145 68 31 = (136192, 12064240, 5880544, 1224915408) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_146_68_31 : statsWU 146 68 31 = (137408, 12241776, 5935280, 1250835664) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_147_68_31 : statsWU 147 68 31 = (138624, 12420528, 5990016, 1277112208) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_148_68_31 : statsWU 148 68 31 = (139840, 12600496, 6044752, 1303747472) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_150_68_31 : statsWU 150 68 31 = (142272, 12964080, 6154224, 1358103888) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_151_68_31 : statsWU 151 68 31 = (143488, 13147696, 6208960, 1385829904) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_152_68_31 : statsWU 152 68 31 = (144704, 13332528, 6263696, 1413924368) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_153_68_31 : statsWU 153 68 31 = (145920, 13518576, 6318432, 1442389712) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_154_68_31 : statsWU 154 68 31 = (147136, 13705840, 6373168, 1471228368) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_155_68_31 : statsWU 155 68 31 = (148352, 13894320, 6427904, 1500442768) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_156_68_31 : statsWU 156 68 31 = (149568, 14084016, 6482640, 1530035344) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_157_68_31 : statsWU 157 68 31 = (150784, 14274928, 6537376, 1560008528) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_158_68_31 : statsWU 158 68 31 = (152000, 14467056, 6592112, 1590364752) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_159_68_31 : statsWU 159 68 31 = (153216, 14660400, 6646848, 1621106448) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_160_68_31 : statsWU 160 68 31 = (154432, 14854960, 6701584, 1652236048) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_161_68_31 : statsWU 161 68 31 = (155648, 15050736, 6756320, 1683755984) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_162_68_31 : statsWU 162 68 31 = (156864, 15247728, 6811056, 1715668688) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_163_68_31 : statsWU 163 68 31 = (158080, 15445936, 6865792, 1747976592) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_164_68_31 : statsWU 164 68 31 = (159296, 15645360, 6920528, 1780682128) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_165_68_31 : statsWU 165 68 31 = (160512, 15846000, 6975264, 1813787728) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_166_68_31 : statsWU 166 68 31 = (161728, 16047856, 7030000, 1847295824) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_167_68_31 : statsWU 167 68 31 = (162944, 16250928, 7084736, 1881208848) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_168_68_31 : statsWU 168 68 31 = (164160, 16455216, 7139472, 1915529232) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_169_68_31 : statsWU 169 68 31 = (165376, 16660720, 7194208, 1950259408) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_170_68_31 : statsWU 170 68 31 = (166592, 16867440, 7248944, 1985401808) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_171_68_31 : statsWU 171 68 31 = (167808, 17075376, 7303680, 2020958864) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_172_68_31 : statsWU 172 68 31 = (169024, 17284528, 7358416, 2056933008) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_173_68_31 : statsWU 173 68 31 = (170240, 17494896, 7413152, 2093326672) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_174_68_31 : statsWU 174 68 31 = (171456, 17706480, 7467888, 2130142288) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_175_68_31 : statsWU 175 68 31 = (172672, 17919280, 7522624, 2167382288) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_176_68_31 : statsWU 176 68 31 = (173888, 18133296, 7577360, 2205049104) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_177_68_31 : statsWU 177 68 31 = (175104, 18348528, 7632096, 2243145168) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_178_68_31 : statsWU 178 68 31 = (176320, 18564976, 7686832, 2281672912) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_179_68_31 : statsWU 179 68 31 = (177536, 18782640, 7741568, 2320634768) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_188_68_31 : statsWU 188 68 31 = (188480, 20796336, 8234192, 2691227792) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_217_68_31 : statsWU 217 68 31 = (223744, 27954928, 9821536, 4146890448) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_243_68_31 : statsWU 243 68 31 = (255360, 35242416, 11244672, 5828434832) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_244_68_31 : statsWU 244 68 31 = (256576, 35539120, 11299408, 5900830608) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_245_68_31 : statsWU 245 68 31 = (257792, 35837040, 11354144, 5973821008) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_246_68_31 : statsWU 246 68 31 = (259008, 36136176, 11408880, 6047408464) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_247_68_31 : statsWU 247 68 31 = (260224, 36436528, 11463616, 6121595408) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_248_68_31 : statsWU 248 68 31 = (261440, 36738096, 11518352, 6196384272) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_252_68_31 : statsWU 252 68 31 = (266304, 37956528, 11737296, 6501607568) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_253_68_31 : statsWU 253 68 31 = (267520, 38264176, 11792032, 6579442512) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_260_68_31 : statsWU 260 68 31 = (276032, 40451760, 12175184, 7141685648) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_261_68_31 : statsWU 261 68 31 = (277248, 40769136, 12229920, 7224520784) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_267_68_31 : statsWU 267 68 31 = (284544, 42698928, 12558336, 7734972048) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_268_68_31 : statsWU 268 68 31 = (285760, 43024816, 12613072, 7822310032) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)

def baseRank_69_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1259 2551 3876) (quad 6456 9099 11805 15759)) (n (quad 19803 23937 29309 34795) (quad 40395 47220 54180 61275))) (n (n (quad 69579 78036 86646 96446) (quad 106414 116550 127854 139338)) (n (quad 151002 163809 176805 189990) (quad 204290 218785 233475 249249)))) (n (n (n (quad 265221 281391 298611 316029) (quad 333646 352277 371106 390134)) (n (quad 410141 430345 450749 472096) (quad 493640 515384 538036 560884))) (n (n (quad 583933 607854 631971 656289) (quad 681444 706794 732346 758699)) (n (quad 785247 811997 839513 867223) (quad 895136 923779 952616 981656))))) (n (n (n (n (quad 1011391 1041319 1071451 1102242) (quad 1133226 1164414 1196226 1228230)) (n (quad 1260439 1293236 1326225 1359419) (quad 1393166 1427104 1461248 1495909))) (n (n (quad 1530761 1565819 1601359 1637089) (quad 1673026 1709409 1745982 1782762)) (n (quad 1819953 1857333 1894921 1932884) (quad 1971036 2009396 2048096 2086984)))) (n (n (n (quad 2126081 2165482 2205071 2244869) (quad 2284936 2325190 2365654 2406351)) (n (quad 2447235 2488329 2529621 2571100) (quad 2612755 2654575 2696550 2738670))) (n (n (quad 2780925 2823306 2865804 2908410) (quad 2951116 2993914 3036796 3079755)) (n (quad 3122784 3165876 3209025 3252225) (quad 3295470 3338755 3382075 3425425)))))) (n (n (n (n (n (quad 3468801 3512199 3555615 3599046) (quad 3642489 3685941 3729400 3772864)) (n (quad 3816331 3859800 3903270 3946740) (quad 3990210 4033680 4077150 4120620))) (quadraticTree 4 4164090 43470 0)) (quadraticTree 5 4859610 43470 0)) (quadraticTree 6 6250650 43470 0))) (quadraticTree 8 9032730 43470 0)) (quadraticTree 9 20161050 43470 0))
def tailRank_69_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30380 33667 37211 41024)) (n (quad 45118 49505 54196 59204) (quad 64540 70216 76244 82636))) (n (n (quad 89403 96558 104112 112077) (quad 120465 129288 138557 148285)) (n (quad 158483 169163 180337 192017) (quad 204214 216941 230209 244030))))) (n (n (n (n (quad 258416 273379 288930 305082) (quad 321846 339234 357258 375930)) (n (quad 395261 415264 435950 457331) (quad 479419 502226 525763 550043))) (n (n (quad 575077 600877 627455 654823) (quad 682992 711975 741783 772428)) (n (quad 803922 836277 869504 903616) (quad 938624 974540 1011376 1049144)))) (n (n (n (quad 1087855 1127522 1168156 1209769) (quad 1252373 1295980 1340601 1386249)) (n (quad 1432935 1480671 1529469 1579340) (quad 1630295 1682345 1735500 1789770))) (n (n (quad 1845165 1901694 1959366 2018190) (quad 2078174 2139326 2201654 2265165)) (n (quad 2329866 2395764 2462865 2531175) (quad 2600700 2671445 2743415 2816615)))))) (n (n (n (n (n (quad 2891049 2966721 3043635 3121794) (quad 3201201 3281859 3363770 3446936)) (n (quad 3531359 3617040 3703980 3792180) (quad 3881640 3972360 4064340 4157580))) (quadraticTree 4 4252080 95760 1260)) (quadraticTree 5 5935440 115920 1260)) (quadraticTree 6 10269840 156240 1260))) (quadraticTree 8 22809360 236880 1260)) (quadraticTree 9 124577040 559440 1260))
theorem rank_eq_69_34 : buildWUTables 69 34 = (baseRank_69_34, tailRank_69_34) := by
  decide +kernel
private theorem baseStats_69_34 : tailBase 69 34 = (43470, 2095590, 1727880, 109491900) := by decide +kernel
private theorem plateStats_69_34 : tailPlate 69 34 = (1260, 57750) := by decide +kernel
theorem groupStats_250_69_34 : statsWU 250 69 34 = (272790, 38672130, 12238380, 6576430560) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)
theorem groupStats_251_69_34 : statsWU 251 69 34 = (274050, 38988390, 12296130, 6655811820) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)
theorem groupStats_252_69_34 : statsWU 252 69 34 = (275310, 39305910, 12353880, 6735826860) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)
theorem groupStats_255_69_34 : statsWU 255 69 34 = (279090, 40266030, 12527130, 6979699860) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)
theorem groupStats_261_69_34 : statsWU 261 69 34 = (286650, 42220290, 12873630, 7484898120) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)
theorem groupStats_262_69_34 : statsWU 262 69 34 = (287910, 42550410, 12931380, 7571389560) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)
theorem groupStats_263_69_34 : statsWU 263 69 34 = (289170, 42881790, 12989130, 7658542500) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)
theorem groupStats_264_69_34 : statsWU 264 69 34 = (290430, 43214430, 13046880, 7746359460) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)
theorem groupStats_265_69_34 : statsWU 265 69 34 = (291690, 43548330, 13104630, 7834842960) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)
theorem groupStats_266_69_34 : statsWU 266 69 34 = (292950, 43883490, 13162380, 7923995520) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)

def baseRank_70_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1295 2624 3986) (quad 6639 9357 12138 16203)) (n (quad 20361 24609 30131 35771) (quad 41525 48540 55695 62985))) (n (n (quad 71520 80214 89061 99134) (quad 109382 119798 131418 143226)) (n (quad 155214 168381 181746 195300) (quad 210005 224915 240020 256245)))) (n (n (n (quad 272679 289311 307029 324957) (quad 343083 362259 381645 401229)) (n (quad 421827 442635 463641 485625) (quad 507819 530211 553545 577089))) (n (n (quad 600831 625479 650337 675393) (quad 701319 727455 753789 780957)) (n (quad 808335 835911 864285 892869) (quad 921651 951195 980949 1010901))))) (n (n (n (n (quad 1041579 1072467 1103553 1135329) (quad 1167315 1199499 1232337 1265385)) (n (quad 1298631 1332495 1366569 1400841) (quad 1435695 1470759 1506021 1541829))) (n (n (quad 1577847 1614063 1650789 1687725) (quad 1724859 1762467 1800285 1838301)) (n (quad 1876755 1915419 1954281 1993545) (quad 2033019 2072691 2112729 2152977)))) (n (n (n (quad 2193423 2234199 2275185 2316369) (quad 2357847 2399535 2441421 2483565)) (n (quad 2525919 2568471 2611245 2654229) (quad 2697411 2740780 2784325 2828035))) (n (n (quad 2871900 2915910 2960055 3004326) (quad 3048714 3093210 3137806 3182494)) (n (quad 3227266 3272115 3317034 3362016) (quad 3407055 3452145 3497280 3542455)))))) (n (n (n (n (n (quad 3587665 3632905 3678171 3723459) (quad 3768765 3814086 3859419 3904761)) (n (quad 3950110 3995464 4040821 4086180) (quad 4131540 4176900 4222260 4267620))) (quadraticTree 4 4312980 45360 0)) (quadraticTree 5 5038740 45360 0)) (quadraticTree 6 6490260 45360 0))) (quadraticTree 8 9393300 45360 0)) (quadraticTree 9 21005460 45360 0))
def tailRank_70_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33669 37215 41031)) (n (quad 45129 49521 54219 59235) (quad 64581 70269 76311 82719))) (n (n (quad 89505 96681 104259 112251) (quad 120669 129525 138831 148599)) (n (quad 158841 169569 180795 192531) (quad 204789 217581 230919 244815))))) (n (n (n (n (quad 259281 274329 289971 306219) (quad 323085 340581 358719 377511)) (n (quad 396969 417105 437931 459459) (quad 481701 504669 528375 552831))) (n (n (quad 578049 604041 630819 658395) (quad 686781 715989 746031 776919)) (n (quad 808665 841281 874779 909171) (quad 944469 980685 1017831 1055919)))) (n (n (n (quad 1094961 1134969 1175955 1217931) (quad 1260909 1304901 1349919 1395975)) (n (quad 1443081 1491249 1540491 1590819) (quad 1642245 1694780 1748435 1803221))) (n (n (quad 1859148 1916226 1974465 2033874) (quad 2094462 2156238 2219210 2283386)) (n (quad 2348774 2415381 2483214 2552280) (quad 2622585 2694135 2766936 2840993)))))) (n (n (n (n (n (quad 2916311 2992895 3070749 3149877) (quad 3230283 3311970 3394941 3479199)) (n (quad 3564746 3651584 3739715 3829140) (quad 3919860 4011876 4105188 4199796))) (quadraticTree 4 4295700 97200 1296)) (quadraticTree 5 6006420 117936 1296)) (quadraticTree 6 10423188 159408 1296))) (quadraticTree 8 23238036 242352 1296)) (quadraticTree 9 127581588 574128 1296))
theorem rank_eq_70_37 : buildWUTables 70 37 = (baseRank_70_37, tailRank_70_37) := by
  decide +kernel
private theorem baseStats_70_37 : tailBase 70 37 = (45360, 2218860, 1829730, 117629820) := by decide +kernel
private theorem plateStats_70_37 : tailPlate 70 37 = (1296, 60270) := by decide +kernel
theorem groupStats_257_70_37 : statsWU 257 70 37 = (289008, 42055308, 13160490, 7348493340) :=
  statsWU_of_cached (by decide) baseStats_70_37 plateStats_70_37 (by decide +kernel)
theorem groupStats_258_70_37 : statsWU 258 70 37 = (290304, 42389676, 13220760, 7434760284) :=
  statsWU_of_cached (by decide) baseStats_70_37 plateStats_70_37 (by decide +kernel)
theorem groupStats_259_70_37 : statsWU 259 70 37 = (291600, 42725340, 13281030, 7521697260) :=
  statsWU_of_cached (by decide) baseStats_70_37 plateStats_70_37 (by decide +kernel)

def baseRank_88_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2020 4081 6186) (quad 10304 14504 18787 25075)) (n (quad 31482 38009 46530 55204) (quad 64032 74840 85832 97009))) (n (n (quad 110149 123501 137066 152574) (quad 168319 184302 202205 220367)) (n (quad 238789 259105 279699 300572) (quad 323310 346342 369669 394829)))) (n (n (n (quad 420296 446071 473644 501534) (quad 529742 559710 590002 620619)) (n (quad 652955 685619 718612 753280) (quad 788278 823607 860567 897857))) (n (n (quad 935481 974689 1014229 1054102) (quad 1095515 1137258 1179337 1222908)) (n (quad 1266811 1311049 1356735 1402751) (quad 1449105 1496859 1544945 1593368))))) (n (n (n (n (quad 1643147 1693256 1743705 1795462) (quad 1847551 1899979 1953671 2007693)) (n (quad 2062057 2117637 2173549 2229802) (quad 2287227 2344982 2403081 2462304))) (n (n (quad 2521859 2581757 2642735 2704043) (quad 2765697 2828383 2891401 2954764)) (n (quad 3019115 3083796 3148825 3214794) (quad 3281095 3347743 3415287 3483161)))) (n (n (n (quad 3551385 3620457 3689861 3759614) (quad 3830171 3901058 3972297 4044292)) (n (quad 4116619 4189297 4262687 4336407) (quad 4410481 4485219 4560289 4635712))) (n (n (quad 4711755 4788128 4864857 4942158) (quad 5019791 5097779 5176295 5255141)) (n (quad 5334345 5414029 5494045 5574418) (quad 5655227 5736366 5817865 5899752)))))) (n (n (n (n (n (quad 5981971 6064549 6147471 6230724) (quad 6314292 6398204 6482403 6566917)) (n (quad 6651732 6736834 6822209 6907844) (quad 6993726 7079842 7166180 7252728))) (n (n (quad 7339474 7426407 7513516 7600790) (quad 7688219 7775793 7863502 7951337)) (n (quad 8039289 8127349 8215509 8303761) (quad 8392097 8480510 8568993 8657539)))) (n (n (n (quad 8746142 8834796 8923495 9012234) (quad 9101008 9189812 9278642 9367494)) (n (quad 9456364 9545249 9634146 9723052) (quad 9811965 9900883 9989804 10078727))) (quadraticTree 4 10167651 88924 0))) (quadraticTree 6 11590435 88924 0))) (quadraticTree 8 17281571 88924 0)) (quadraticTree 9 40046115 88924 0))
def tailRank_88_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64739 70497 76628 83148))) (n (n (quad 90070 97411 105184 113406) (quad 122090 131253 140908 151072)) (n (quad 161758 172983 184760 197106) (quad 210034 223561 237700 252468))))) (n (n (n (n (quad 267878 283947 300688 318118) (quad 336250 355101 374684 395016)) (n (quad 416110 437983 460648 484122) (quad 508418 533553 559540 586396))) (n (n (quad 614134 642771 672320 702798) (quad 734218 766597 799948 834288)) (n (quad 869630 905991 943384 981826) (quad 1021330 1061913 1103588 1146372)))) (n (n (n (quad 1190278 1235323 1281520 1328886) (quad 1377434 1427181 1478140 1530328)) (n (quad 1583758 1638447 1694408 1751658) (quad 1810210 1870081 1931284 1993836))) (n (n (quad 2057750 2123043 2189728 2257822) (quad 2327338 2398293 2470700 2544576)) (n (quad 2619934 2696791 2775160 2855058) (quad 2936498 3019497 3104068 3190228)))))) (n (n (n (n (n (quad 3277990 3367371 3458384 3551045) (quad 3645368 3741368 3839059 3938456)) (n (quad 4039573 4142424 4247023 4353383) (quad 4461517 4571438 4683158 4796689))) (n (n (quad 4912043 5029231 5148264 5269153) (quad 5391908 5516539 5643056 5771468)) (n (quad 5901784 6034013 6168163 6304242) (quad 6442258 6582218 6724129 6867998)))) (n (n (n (quad 7013831 7161634 7311413 7463173) (quad 7616919 7772656 7930388 8090119)) (n (quad 8251853 8415593 8581342 8749103) (quad 8918878 9090669 9264478 9440306))) (quadraticTree 4 9618154 179869 2021))) (quadraticTree 6 12738578 212205 2021))) (quadraticTree 8 30394034 341549 2021)) (quadraticTree 9 183796018 858925 2021))
theorem rank_eq_88_42 : buildWUTables 88 42 = (baseRank_88_42, tailRank_88_42) := by
  decide +kernel
private theorem baseStats_88_42 : tailBase 88 42 = (88924, 5482973, 4514226, 366130423) := by decide +kernel
private theorem plateStats_88_42 : tailPlate 88 42 = (2021, 118121) := by decide +kernel
theorem groupStats_260_88_42 : statsWU 260 88 42 = (438557, 66319115, 24949159, 11823603833) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_261_88_42 : statsWU 261 88 42 = (440578, 66846596, 25067280, 11961276374) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_262_88_42 : statsWU 262 88 42 = (442599, 67376098, 25185401, 12100005898) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_263_88_42 : statsWU 263 88 42 = (444620, 67907621, 25303522, 12239796447) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_264_88_42 : statsWU 264 88 42 = (446641, 68441165, 25421643, 12380652063) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_265_88_42 : statsWU 265 88 42 = (448662, 68976730, 25539764, 12522576788) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_266_88_42 : statsWU 266 88 42 = (450683, 69514316, 25657885, 12665574664) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_267_88_42 : statsWU 267 88 42 = (452704, 70053923, 25776006, 12809649733) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_268_88_42 : statsWU 268 88 42 = (454725, 70595551, 25894127, 12954806037) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_269_88_42 : statsWU 269 88 42 = (456746, 71139200, 26012248, 13101047618) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_270_88_42 : statsWU 270 88 42 = (458767, 71684870, 26130369, 13248378518) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_271_88_42 : statsWU 271 88 42 = (460788, 72232561, 26248490, 13396802779) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_272_88_42 : statsWU 272 88 42 = (462809, 72782273, 26366611, 13546324443) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_273_88_42 : statsWU 273 88 42 = (464830, 73334006, 26484732, 13696947552) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_274_88_42 : statsWU 274 88 42 = (466851, 73887760, 26602853, 13848676148) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_275_88_42 : statsWU 275 88 42 = (468872, 74443535, 26720974, 14001514273) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_276_88_42 : statsWU 276 88 42 = (470893, 75001331, 26839095, 14155465969) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_277_88_42 : statsWU 277 88 42 = (472914, 75561148, 26957216, 14310535278) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_278_88_42 : statsWU 278 88 42 = (474935, 76122986, 27075337, 14466726242) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_279_88_42 : statsWU 279 88 42 = (476956, 76686845, 27193458, 14624042903) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_280_88_42 : statsWU 280 88 42 = (478977, 77252725, 27311579, 14782489303) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_281_88_42 : statsWU 281 88 42 = (480998, 77820626, 27429700, 14942069484) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_282_88_42 : statsWU 282 88 42 = (483019, 78390548, 27547821, 15102787488) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_283_88_42 : statsWU 283 88 42 = (485040, 78962491, 27665942, 15264647357) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_284_88_42 : statsWU 284 88 42 = (487061, 79536455, 27784063, 15427653133) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_285_88_42 : statsWU 285 88 42 = (489082, 80112440, 27902184, 15591808858) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_286_88_42 : statsWU 286 88 42 = (491103, 80690446, 28020305, 15757118574) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_287_88_42 : statsWU 287 88 42 = (493124, 81270473, 28138426, 15923586323) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_288_88_42 : statsWU 288 88 42 = (495145, 81852521, 28256547, 16091216147) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_289_88_42 : statsWU 289 88 42 = (497166, 82436590, 28374668, 16260012088) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_290_88_42 : statsWU 290 88 42 = (499187, 83022680, 28492789, 16429978188) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_291_88_42 : statsWU 291 88 42 = (501208, 83610791, 28610910, 16601118489) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_292_88_42 : statsWU 292 88 42 = (503229, 84200923, 28729031, 16773437033) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_297_88_42 : statsWU 297 88 42 = (513334, 87181898, 29319636, 17652844868) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_298_88_42 : statsWU 298 88 42 = (515355, 87784156, 29437757, 17832317752) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_316_88_42 : statsWU 316 88 42 = (551733, 98970391, 31563935, 21273064189) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_317_88_42 : statsWU 317 88 42 = (553754, 99611048, 31682056, 21476152458) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_318_88_42 : statsWU 318 88 42 = (555775, 100253726, 31800177, 21680524062) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_319_88_42 : statsWU 319 88 42 = (557796, 100898425, 31918298, 21886183043) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_320_88_42 : statsWU 320 88 42 = (559817, 101545145, 32036419, 22093133443) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)

def baseRank_89_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2069 4181 6336) (quad 10556 14859 19245 25689)) (n (quad 32253 38937 47669 56555) (quad 65595 76670 87930 99375))) (n (n (quad 112839 126516 140406 156296) (quad 172424 188790 207134 225738)) (n (quad 244602 265419 286515 307890) (quad 331190 354785 378675 404459)))) (n (n (n (quad 430551 456951 485211 513789) (quad 542685 573404 604448 635817)) (n (quad 668969 702450 736260 771810) (quad 807690 843900 881805 920039))) (n (n (quad 958604 998818 1039361 1080235) (quad 1122713 1165519 1208657 1253353)) (n (quad 1298377 1343733 1390602 1437798) (quad 1485327 1534323 1583646 1633302))))) (n (n (n (n (quad 1684380 1735784 1787522 1840636) (quad 1894076 1947850 2002955 2058385)) (n (quad 2114150 2171200 2228575 2286285) (quad 2345235 2404509 2464119 2524923))) (n (n (quad 2586051 2647515 2710128 2773064) (quad 2836337 2900713 2965412 3030448)) (n (quad 3096542 3162958 3229712 3297478) (quad 3365566 3433992 3503385 3573099)))) (n (n (n (quad 3643152 3714126 3785421 3857055) (quad 3929565 4002395 4075565 4149565)) (n (quad 4223885 4298545 4373990 4449754) (quad 4525859 4602703 4679866 4757370))) (n (n (quad 4835568 4914084 4992942 5072448) (quad 5152272 5232438 5313207 5394293)) (n (quad 5475722 5557708 5640011 5722657) (quad 5805815 5889289 5973107 6057391)))))) (n (n (n (n (n (quad 6141991 6226935 6312300 6397980) (quad 6484005 6570405 6657120 6744180)) (n (quad 6831570 6919275 7007281 7095574) (quad 7184140 7272966 7362039 7451346))) (n (n (quad 7540875 7630614 7720551 7810675) (quad 7900975 7991440 8082060 8172825)) (n (quad 8263725 8354751 8445894 8537145) (quad 8628496 8719939 8811466 8903070)))) (n (n (n (quad 8994744 9086481 9178275 9270120) (quad 9362010 9453940 9545905 9637900)) (n (quad 9729921 9821964 9914025 10006101) (quad 10098189 10190286 10282390 10374499))) (n (n (quad 10466611 10558725 10650840 10742955) (quad 10835070 10927185 11019300 11111415)) (n (quad 11203530 11295645 11387760 11479875) (quad 11571990 11664105 11756220 11848335))))) (quadraticTree 6 11940450 92115 0))) (quadraticTree 8 17835810 92115 0)) (quadraticTree 9 41417250 92115 0))
def tailRank_89_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76635 83161))) (n (n (quad 90092 97444 105232 113471) (quad 122176 131363 141046 151241)) (n (quad 161963 173227 185048 197442) (quad 210423 224007 238209 253044))))) (n (n (n (n (quad 268527 284674 301499 319018) (quad 337246 356198 375889 396335)) (n (quad 417550 439550 462350 485965) (quad 510410 535701 561852 588879))) (n (n (quad 616797 645621 675366 706048) (quad 737681 770281 803863 838442)) (n (quad 874033 910652 948313 987032) (quad 1026824 1067704 1109687 1152789)))) (n (n (n (quad 1197024 1242408 1288956 1336683) (quad 1385604 1435735 1487090 1539685)) (n (quad 1593535 1648655 1705060 1762766) (quad 1821787 1882139 1943837 2006896))) (n (n (quad 2071331 2137158 2204391 2273046) (quad 2343138 2414682 2487693 2562187)) (n (quad 2638178 2715682 2794714 2875289) (quad 2957422 3041129 3126424 3213323)))))) (n (n (n (n (n (quad 3301841 3391993 3483794 3577260) (quad 3672405 3769245 3867795 3968070)) (n (quad 4070085 4173855 4279394 4386716) (quad 4495835 4606764 4719516 4834104))) (n (n (quad 4950540 5068836 5189004 5311055) (quad 5435000 5560850 5688615 5818305)) (n (quad 5949930 6083499 6219021 6356505) (quad 6495959 6637391 6780809 6926220)))) (n (n (n (quad 7073631 7223049 7374480 7527930) (quad 7683405 7840910 8000450 8162030)) (n (quad 8325654 8491326 8659050 8828829) (quad 9000666 9174564 9350525 9528551))) (n (n (quad 9708644 9890805 10075035 10261335) (quad 10449705 10640145 10832655 11027235)) (n (quad 11223885 11422605 11623395 11826255) (quad 12031185 12238185 12447255 12658395))))) (quadraticTree 6 12871605 215280 2070))) (quadraticTree 8 30822645 347760 2070)) (quadraticTree 9 187414005 877680 2070))
theorem rank_eq_89_45 : buildWUTables 89 45 = (baseRank_89_45, tailRank_89_45) := by
  decide +kernel
private theorem baseStats_89_45 : tailBase 89 45 = (92115, 5745630, 4736160, 388076700) := by decide +kernel
private theorem plateStats_89_45 : tailPlate 89 45 = (2070, 122475) := by decide +kernel
theorem groupStats_260_89_45 : statsWU 260 89 45 = (448155, 67874610, 25801860, 12107311320) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_268_89_45 : statsWU 268 89 45 = (464715, 72254730, 26781660, 13265940000) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_269_89_45 : statsWU 269 89 45 = (466785, 72811560, 26904135, 13415727270) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_270_89_45 : statsWU 270 89 45 = (468855, 73370460, 27026610, 13566630270) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_271_89_45 : statsWU 271 89 45 = (470925, 73931430, 27149085, 13718653140) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_272_89_45 : statsWU 272 89 45 = (472995, 74494470, 27271560, 13871800020) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_273_89_45 : statsWU 273 89 45 = (475065, 75059580, 27394035, 14026075050) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_274_89_45 : statsWU 274 89 45 = (477135, 75626760, 27516510, 14181482370) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_275_89_45 : statsWU 275 89 45 = (479205, 76196010, 27638985, 14338026120) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_276_89_45 : statsWU 276 89 45 = (481275, 76767330, 27761460, 14495710440) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_277_89_45 : statsWU 277 89 45 = (483345, 77340720, 27883935, 14654539470) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_278_89_45 : statsWU 278 89 45 = (485415, 77916180, 28006410, 14814517350) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_279_89_45 : statsWU 279 89 45 = (487485, 78493710, 28128885, 14975648220) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_280_89_45 : statsWU 280 89 45 = (489555, 79073310, 28251360, 15137936220) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_281_89_45 : statsWU 281 89 45 = (491625, 79654980, 28373835, 15301385490) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_282_89_45 : statsWU 282 89 45 = (493695, 80238720, 28496310, 15466000170) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_283_89_45 : statsWU 283 89 45 = (495765, 80824530, 28618785, 15631784400) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_284_89_45 : statsWU 284 89 45 = (497835, 81412410, 28741260, 15798742320) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_285_89_45 : statsWU 285 89 45 = (499905, 82002360, 28863735, 15966878070) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_286_89_45 : statsWU 286 89 45 = (501975, 82594380, 28986210, 16136195790) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_287_89_45 : statsWU 287 89 45 = (504045, 83188470, 29108685, 16306699620) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_288_89_45 : statsWU 288 89 45 = (506115, 83784630, 29231160, 16478393700) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_289_89_45 : statsWU 289 89 45 = (508185, 84382860, 29353635, 16651282170) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_290_89_45 : statsWU 290 89 45 = (510255, 84983160, 29476110, 16825369170) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_291_89_45 : statsWU 291 89 45 = (512325, 85585530, 29598585, 17000658840) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_294_89_45 : statsWU 294 89 45 = (518535, 87405060, 29966010, 17533785270) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_295_89_45 : statsWU 295 89 45 = (520605, 88015710, 30088485, 17713927020) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_296_89_45 : statsWU 296 89 45 = (522675, 88628430, 30210960, 17895292140) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_314_89_45 : statsWU 314 89 45 = (559935, 100011360, 32415510, 21373780170) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_315_89_45 : statsWU 315 89 45 = (562005, 100663410, 32537985, 21579175920) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_316_89_45 : statsWU 316 89 45 = (564075, 101317530, 32660460, 21785877840) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_317_89_45 : statsWU 317 89 45 = (566145, 101973720, 32782935, 21993890070) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_318_89_45 : statsWU 318 89 45 = (568215, 102631980, 32905410, 22203216750) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)

def baseRank_107_50 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2957 5963 9024) (quad 15032 21141 27352 36502)) (n (quad 45798 55244 67615 80177) (quad 92932 108597 124494 140625))) (n (n (quad 159648 178941 198506 220942) (quad 243683 266731 292626 318858)) (n (quad 345429 374820 404577 434702) (quad 467617 500924 534625 571083)))) (n (n (n (quad 607956 645246 685257 725703) (quad 766586 810151 854168 898639)) (n (quad 945750 993327 1041372 1092012) (quad 1143129 1194725 1248868 1303496))) (n (n (quad 1358611 1416222 1474323 1532916) (quad 1593952 1655481 1717507 1781921)) (n (quad 1846832 1912242 1979987 2048229) (quad 2116975 2187998 2259522 2331549))))) (n (n (n (n (quad 2405800 2480549 2555806 2633227) (quad 2711150 2789579 2870119 2951158)) (n (quad 3032708 3116309 3200413 3285026) (quad 3371637 3458748 3546373 3635936))) (n (n (quad 3726003 3816582 3909046 4002011) (quad 4095493 4190800 4286612 4382939)) (n (quad 4481038 4579639 4678760 4779593) (quad 4880932 4982789 5086305 5190324)))) (n (n (n (quad 5294866 5401007 5507655 5614824) (quad 5723539 5832758 5942503 6053734)) (n (quad 6165473 6277736 6391432 6505633) (quad 6620363 6736466 6853078 6970217))) (n (n (quad 7088676 7207641 7327138 7447895) (quad 7569162 7690959 7813963 7937474)) (n (quad 8061520 8186713 8312417 8438654) (quad 8565985 8693824 8822201 8951612)))))) (n (n (n (n (n (quad 9081535 9211994 9343434 9475383) (quad 9607873 9741284 9875208 10009671)) (n (quad 10145002 10280843 10417228 10554421) (quad 10692128 10830377 10969381 11108896))) (n (n (quad 11248958 11389715 11530987 11672804) (quad 11815263 11958234 12101755 12245858)) (n (quad 12390477 12535644 12681340 12827550) (quad 12974255 13121488 13269182 13417370)))) (n (n (n (quad 13566034 13715158 13864724 14014766) (quad 14165216 14316108 14467425 14619150)) (n (quad 14771267 14923760 15076613 15229811) (quad 15383339 15537182 15691326 15845757))) (n (n (quad 16000461 16155425 16310636 16466081) (quad 16621748 16777625 16933700 17089962)) (n (quad 17246400 17403003 17559761 17716664) (quad 17873702 18030866 18188147 18345536))))) (n (n (n (n (quad 18503025 18660606 18818271 18976013) (quad 19133825 19291700 19449632 19607615)) (n (quad 19765643 19923711 20081814 20239947) (quad 20398106 20556287 20714486 20872700))) (n (n (quad 21030926 21189161 21347403 21505650) (quad 21663900 21822152 21980405 22138658)) (n (quad 22296911 22455164 22613417 22771670) (quad 22929923 23088176 23246429 23404682)))) (quadraticTree 5 23562935 158253 0)))) (quadraticTree 8 28627031 158253 0)) (quadraticTree 9 69139799 158253 0))
def tailRank_107_50 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122264 131496 141238 151509)) (n (quad 162325 173705 185665 198225) (quad 211400 225211 239673 254807))))) (n (n (n (n (quad 270628 287158 304411 322409) (quad 341167 360706 381041 402194)) (n (quad 424179 447018 470726 495324) (quad 520827 547257 574628 602962))) (n (n (quad 632274 662585 693910 726271) (quad 759682 794165 829735 866413)) (n (quad 904214 943160 983265 1024551) (quad 1067033 1110732 1155663 1201848)))) (n (n (n (quad 1249301 1298044 1348092 1399466) (quad 1452181 1506259 1561714 1618568)) (n (quad 1676836 1736539 1797692 1860317) (quad 1924428 1990047 2057189 2125875))) (n (n (quad 2196120 2267946 2341367 2416405) (quad 2493075 2571398 2651389 2733070)) (n (quad 2816455 2901566 2988418 3077032) (quad 3167423 3259613 3353616 3449454)))))) (n (n (n (n (n (quad 3547142 3646701 3748146 3851499) (quad 3956774 4063993 4173171 4284329)) (n (quad 4397482 4512652 4629853 4749107) (quad 4870429 4993840 5119355 5246996))) (n (n (quad 5376777 5508720 5642840 5779158) (quad 5917689 6058455 6201470 6346756)) (n (quad 6494328 6644207 6796408 6950952) (quad 7107854 7267134 7428808 7592895)))) (n (n (n (quad 7759411 7928375 8099803 8273713) (quad 8450122 8629047 8810505 8994513)) (n (quad 9181087 9370243 9561997 9756364) (quad 9953359 10152997 10355292 10560258))) (n (n (quad 10767909 10978258 11191318 11407102) (quad 11625622 11846890 12070918 12297717)) (n (quad 12527298 12759672 12994849 13232839) (quad 13473652 13717297 13963783 14213119))))) (n (n (n (n (quad 14465313 14720373 14978307 15239122) (quad 15502825 15769423 16038922 16311328)) (n (quad 16586647 16864884 17146044 17430132) (quad 17717152 18007108 18300004 18595843))) (n (n (quad 18894628 19196362 19501047 19808685) (quad 20119278 20432827 20749333 21068797)) (n (quad 21391219 21716599 22044937 22376233) (quad 22710487 23047699 23387869 23730997)))) (quadraticTree 5 24077083 349044 2958)))) (quadraticTree 8 36713659 443700 2958)) (quadraticTree 9 246849979 1200948 2958))
theorem rank_eq_107_50 : buildWUTables 107 50 = (baseRank_107_50, tailRank_107_50) := by
  decide +kernel
private theorem baseStats_107_50 : tailBase 107 50 = (158253, 11885737, 9770631, 966328807) := by decide +kernel
private theorem plateStats_107_50 : tailPlate 107 50 = (2958, 210103) := by decide +kernel
theorem groupStats_288_107_50 : statsWU 288 107 50 = (696609, 118211047, 48009377, 23451574681) :=
  statsWU_of_cached (by decide) baseStats_107_50 plateStats_107_50 (by decide +kernel)
theorem groupStats_289_107_50 : statsWU 289 107 50 = (699567, 119065909, 48219480, 23698629799) :=
  statsWU_of_cached (by decide) baseStats_107_50 plateStats_107_50 (by decide +kernel)
theorem groupStats_290_107_50 : statsWU 290 107 50 = (702525, 119923729, 48429583, 23947397599) :=
  statsWU_of_cached (by decide) baseStats_107_50 plateStats_107_50 (by decide +kernel)
theorem groupStats_291_107_50 : statsWU 291 107 50 = (705483, 120784507, 48639686, 24197883997) :=
  statsWU_of_cached (by decide) baseStats_107_50 plateStats_107_50 (by decide +kernel)
theorem groupStats_292_107_50 : statsWU 292 107 50 = (708441, 121648243, 48849789, 24450094909) :=
  statsWU_of_cached (by decide) baseStats_107_50 plateStats_107_50 (by decide +kernel)
theorem groupStats_293_107_50 : statsWU 293 107 50 = (711399, 122514937, 49059892, 24704036251) :=
  statsWU_of_cached (by decide) baseStats_107_50 plateStats_107_50 (by decide +kernel)
theorem groupStats_294_107_50 : statsWU 294 107 50 = (714357, 123384589, 49269995, 24959713939) :=
  statsWU_of_cached (by decide) baseStats_107_50 plateStats_107_50 (by decide +kernel)

def baseRank_108_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3023 6098 9226) (quad 15372 21620 27971 37332)) (n (quad 46842 56502 69161 82013) (quad 95059 111090 127355 143855))) (n (n (quad 163323 183063 203076 226037) (quad 249305 272881 299382 326222)) (n (quad 353402 383481 413928 444744) (quad 478430 512510 546985 584298)))) (n (n (n (quad 622028 660176 701127 742515) (quad 784341 828932 873977 919477)) (n (quad 967701 1016393 1065554 1117395) (quad 1169715 1222515 1277948 1333868))) (n (n (quad 1390276 1449267 1508750 1568726) (quad 1631232 1694232 1757727 1823697)) (n (quad 1890161 1957122 2026501 2096375) (quad 2166746 2239480 2312708 2386435))))) (n (n (n (n (quad 2462468 2538996 2616023 2695301) (quad 2775073 2855346 2937813 3020775)) (n (quad 3104238 3189840 3275936 3362535) (quad 3451216 3540392 3630071 3721777))) (n (n (quad 3813977 3906682 4001357 4096527) (quad 4192202 4289792 4387876 4486467)) (n (quad 4586916 4687860 4789311 4892565) (quad 4996313 5100570 5206573 5313071)))) (n (n (n (quad 5420078 5528776 5637968 5747671) (quad 5859008 5970840 6083183 6197105)) (n (quad 6311521 6426450 6542901 6659847) (quad 6777306 6896232 7015652 7135587))) (n (n (quad 7256932 7378772 7501127 7624837) (quad 7749041 7873762 7999781 8126295)) (n (quad 8253326 8381600 8510368 8639655) (quad 8770128 8901096 9032583 9165201)))))) (n (n (n (n (n (quad 9298313 9431946 9566653 9701855) (quad 9837578 9974320 10111556 10249315)) (n (quad 10388036 10527252 10666991 10807637) (quad 10948777 11090442 11232957 11375967))) (n (n (quad 11519502 11663832 11808656 11954007) (quad 12100096 12246680 12393791 12541585)) (n (quad 12689873 12838690 12988133 13138071) (quad 13288538 13439576 13591108 13743171)))) (n (n (n (quad 13895748 14048820 14202423 14356485) (quad 14511042 14666076 14821569 14977504)) (n (quad 15133864 15290632 15447792 15605328) (quad 15763224 15921465 16080036 16238922))) (n (n (quad 16398109 16557583 16717330 16877337) (quad 17037591 17198079 17358789 17519709)) (n (quad 17680827 17842132 18003613 18165259) (quad 18327060 18489006 18651087 18813294))))) (n (n (n (n (quad 18975618 19138050 19300582 19463206) (quad 19625914 19788699 19951554 20114472)) (n (quad 20277447 20440473 20603544 20766655) (quad 20929801 21092977 21256179 21419403))) (n (n (quad 21582645 21745902 21909171 22072449) (quad 22235734 22399024 22562317 22725612)) (n (quad 22888908 23052204 23215500 23378796) (quad 23542092 23705388 23868684 24031980)))) (quadraticTree 5 24195276 163296 0)))) (quadraticTree 8 29420748 163296 0)) (quadraticTree 9 71224524 163296 0))
def tailRank_108_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151524)) (n (quad 162352 173747 185729 198315) (quad 211524 225374 239884 255071))))) (n (n (n (n (quad 270955 287553 304884 322966) (quad 341818 361457 381903 403173)) (n (quad 425286 448260 472114 496865) (quad 522533 549135 576690 605216))) (n (n (quad 634732 665255 696805 729399) (quad 763056 797794 833632 870587)) (n (quad 908679 947925 988344 1029954) (quad 1072774 1116821 1162115 1208673)))) (n (n (n (quad 1256514 1305656 1356118 1407917) (quad 1461073 1515603 1571526 1628860)) (n (quad 1687624 1747835 1809513 1872675) (quad 1937340 2003526 2071252 2140535))) (n (n (quad 2211395 2283849 2357916 2433614) (quad 2510962 2589977 2670679 2753085)) (n (quad 2837214 2923084 3010714 3100121) (quad 3191325 3284343 3379194 3475896)))))) (n (n (n (n (n (quad 3574468 3674927 3777293 3881583) (quad 3987816 4096010 4206184 4318355)) (n (quad 4432543 4548765 4667040 4787386) (quad 4909822 5034365 5161035 5289849))) (n (n (quad 5420826 5553984 5689342 5826917) (quad 5966729 6108795 6253134 6399764)) (n (quad 6548704 6699971 6853585 7009563) (quad 7167924 7328686 7491868 7657487)))) (n (n (n (quad 7825563 7996113 8169156 8344710) (quad 8522793 8703423 8886618 9072395)) (n (quad 9260771 9451763 9645387 9841659) (quad 10040595 10242210 10446519 10653537))) (n (n (quad 10863278 11075756 11290985 11508978) (quad 11729748 11953308 12179670 12408846)) (n (quad 12640848 12875687 13113374 13353920) (quad 13597335 13843629 14092812 14344893))))) (n (n (n (n (quad 14599881 14857785 15118613 15382373) (quad 15649073 15918720 16191321 16466883)) (n (quad 16745412 17026914 17311395 17598860) (quad 17889314 18182762 18479208 18778656))) (n (n (quad 19081110 19386573 19695048 20006538) (quad 20321045 20638571 20959118 21282687)) (n (quad 21609279 21938895 22271535 22607199) (quad 22945887 23287599 23632335 23980095)))) (quadraticTree 5 24330879 353808 3024)))) (quadraticTree 8 37152639 450576 3024)) (quadraticTree 9 251203455 1224720 3024))
theorem rank_eq_108_53 : buildWUTables 108 53 = (baseRank_108_53, tailRank_108_53) := by
  decide +kernel
private theorem baseStats_108_53 : tailBase 108 53 = (163296, 12383028, 10204038, 1016300124) := by decide +kernel
private theorem plateStats_108_53 : tailPlate 108 53 = (3024, 217197) := by decide +kernel
theorem groupStats_288_108_53 : statsWU 288 108 53 = (710640, 120757140, 49516695, 23968623420) :=
  statsWU_of_cached (by decide) baseStats_108_53 plateStats_108_53 (by decide +kernel)
theorem groupStats_289_108_53 : statsWU 289 108 53 = (713664, 121631076, 49733892, 24221190924) :=
  statsWU_of_cached (by decide) baseStats_108_53 plateStats_108_53 (by decide +kernel)
theorem groupStats_290_108_53 : statsWU 290 108 53 = (716688, 122508036, 49951089, 24475509324) :=
  statsWU_of_cached (by decide) baseStats_108_53 plateStats_108_53 (by decide +kernel)
theorem groupStats_291_108_53 : statsWU 291 108 53 = (719712, 123388020, 50168286, 24731584668) :=
  statsWU_of_cached (by decide) baseStats_108_53 plateStats_108_53 (by decide +kernel)
theorem groupStats_292_108_53 : statsWU 292 108 53 = (722736, 124271028, 50385483, 24989423004) :=
  statsWU_of_cached (by decide) baseStats_108_53 plateStats_108_53 (by decide +kernel)
theorem groupStats_302_108_53 : statsWU 302 108 53 = (752976, 133267428, 52557453, 27666101484) :=
  statsWU_of_cached (by decide) baseStats_108_53 plateStats_108_53 (by decide +kernel)
theorem groupStats_310_108_53 : statsWU 310 108 53 = (777168, 140682276, 54295029, 29938879404) :=
  statsWU_of_cached (by decide) baseStats_108_53 plateStats_108_53 (by decide +kernel)
theorem groupStats_368_108_53 : statsWU 368 108 53 = (952560, 200227860, 66892455, 50203758780) :=
  statsWU_of_cached (by decide) baseStats_108_53 plateStats_108_53 (by decide +kernel)
theorem groupStats_369_108_53 : statsWU 369 108 53 = (955584, 201343716, 67109652, 50615509644) :=
  statsWU_of_cached (by decide) baseStats_108_53 plateStats_108_53 (by decide +kernel)

end Koala7000.Anchor25QCert
