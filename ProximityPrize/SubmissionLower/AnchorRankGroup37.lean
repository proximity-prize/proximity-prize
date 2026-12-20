import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_47_24 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 599 1220 1863) (quad 3101 4380 5700 7608)) (n (quad 9573 11595 14195 16865) (quad 19605 22910 26295 29760))) (n (n (quad 33774 37875 42063 46781) (quad 51590 56490 61898 67398)) (n (quad 72990 79066 85233 91493) (quad 98212 105022 111925 119263)))) (n (n (n (quad 126691 134213 142145 150167) (quad 158283 166785 175376 184062)) (n (quad 193109 202245 211476 221044) (quad 230700 240452 250516 260668))) (n (n (quad 270916 281452 292075 302795) (quad 313778 324848 336015 347421)) (n (quad 358913 370503 382307 394197) (quad 406185 418363 430626 442988))))) (n (n (n (n (quad 455515 468127 480838 493690) (quad 506626 519662 532814 546050)) (n (quad 559386 572814 586326 599915) (quad 613574 627296 641075 654905))) (n (n (quad 668780 682695 696645 710625) (quad 724631 738659 752705 766766)) (n (quad 780839 794921 809010 823104) (quad 837201 851300 865400 879500)))) (quadraticTree 5 893600 14100 0))) (quadraticTree 7 1344800 14100 0)) (quadraticTree 8 3149600 14100 0)) (quadraticTree 9 6759200 14100 0))
def tailRank_47_24 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7874 9087 10432) (quad 11918 13553 15345 17302)))) (n (n (n (quad 19433 21745 24247 26947) (quad 29853 32973 36316 39889)) (n (quad 43701 47760 52074 56651) (quad 61500 66628 72044 77756))) (n (n (quad 83772 90100 96749 103726) (quad 111040 118699 126711 135084)) (n (quad 143827 152947 162453 172353) (quad 182655 193367 204498 216055))))) (n (n (n (n (quad 228047 240482 253368 266713) (quad 280526 294814 309586 324850)) (n (quad 340614 356886 373674 390985) (quad 408826 427204 446125 465595))) (n (n (quad 485620 506205 527355 549075) (quad 571369 594241 617695 641734)) (n (quad 666361 691579 717390 743796) (quad 770799 798400 826600 855400)))) (quadraticTree 5 884800 30000 600))) (quadraticTree 7 2142400 49200 600)) (quadraticTree 8 13316800 126000 600)) (quadraticTree 9 65156800 279600 600))
theorem rank_eq_47_24 : buildWUTables 47 24 = (baseRank_47_24, tailRank_47_24) := by
  decide +kernel
private theorem baseStats_47_24 : tailBase 47 24 = (14100, 460000, 379500, 16295500) := by decide +kernel
private theorem plateStats_47_24 : tailPlate 47 24 = (600, 18700) := by decide +kernel
theorem groupStats_185_47_24 : statsWU 185 47 24 = (97500, 10134400, 2978800, 1272799900) :=
  statsWU_of_cached (by decide) baseStats_47_24 plateStats_47_24 (by decide +kernel)
theorem groupStats_186_47_24 : statsWU 186 47 24 = (98100, 10246000, 2997500, 1293557500) :=
  statsWU_of_cached (by decide) baseStats_47_24 plateStats_47_24 (by decide +kernel)
theorem groupStats_187_47_24 : statsWU 187 47 24 = (98700, 10358200, 3016200, 1314538900) :=
  statsWU_of_cached (by decide) baseStats_47_24 plateStats_47_24 (by decide +kernel)
theorem groupStats_188_47_24 : statsWU 188 47 24 = (99300, 10471000, 3034900, 1335745300) :=
  statsWU_of_cached (by decide) baseStats_47_24 plateStats_47_24 (by decide +kernel)
theorem groupStats_189_47_24 : statsWU 189 47 24 = (99900, 10584400, 3053600, 1357177900) :=
  statsWU_of_cached (by decide) baseStats_47_24 plateStats_47_24 (by decide +kernel)
theorem groupStats_190_47_24 : statsWU 190 47 24 = (100500, 10698400, 3072300, 1378837900) :=
  statsWU_of_cached (by decide) baseStats_47_24 plateStats_47_24 (by decide +kernel)

def baseRank_48_27 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 624 1271 1940) (quad 3229 4561 5934 7920)) (n (quad 9966 12069 14775 17555) (quad 20405 23845 27370 30975))) (n (n (quad 35154 39426 43785 48699) (quad 53711 58814 64450 70186)) (n (quad 76014 82350 88786 95314) (quad 102325 109436 116639 124300)))) (n (n (n (quad 132061 139914 148200 156586) (quad 165064 173950 182936 192014)) (n (quad 201475 211036 220689 230700) (quad 240811 251014 261550 272186))) (n (n (quad 282914 293950 305086 316314) (quad 327825 339436 351139 363100)) (n (quad 375161 387314 399700 412186) (quad 424764 437550 450436 463414))))) (n (n (n (n (quad 476575 489836 503189 516700) (quad 530311 544014 557850 571786)) (n (quad 585814 599950 614186 628514) (quad 642926 657415 671974 686596))) (n (n (quad 701275 716005 730780 745595) (quad 760445 775325 790231 805159)) (n (quad 820105 835066 850039 865021) (quad 880010 895004 910001 925000)))) (quadraticTree 5 940000 15000 0))) (quadraticTree 7 1420000 15000 0)) (quadraticTree 8 3340000 15000 0)) (quadraticTree 9 7180000 15000 0))
def tailRank_48_27 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9089 10436) (quad 11925 13564 15361 17325)))) (n (n (n (quad 19464 21786 24300 27014) (quad 29936 33075 36439 40036)) (n (quad 43875 47964 52311 56925) (quad 61814 66986 72450 78214))) (n (n (quad 84286 90675 97389 104436) (quad 111825 119564 127661 136125)) (n (quad 144964 154186 163800 173814) (quad 184236 195075 206339 218036))))) (n (n (n (n (quad 230175 242764 255811 269325) (quad 283314 297786 312750 328214)) (n (quad 344186 360675 377689 395236) (quad 413324 431960 451151 470904))) (n (n (quad 491225 512120 533595 555655) (quad 578305 601550 625394 649841)) (n (quad 674895 700559 726836 753729) (quad 781240 809371 838124 867500)))) (quadraticTree 5 897500 30625 625))) (quadraticTree 7 2187500 50625 625)) (quadraticTree 8 13747500 130625 625)) (quadraticTree 9 67587500 290625 625))
theorem rank_eq_48_27 : buildWUTables 48 27 = (baseRank_48_27, tailRank_48_27) := by
  decide +kernel
private theorem baseStats_48_27 : tailBase 48 27 = (15000, 500000, 412600, 18095000) := by decide +kernel
private theorem plateStats_48_27 : tailPlate 48 27 = (625, 19900) := by decide +kernel
theorem groupStats_183_48_27 : statsWU 183 48 27 = (100000, 10317500, 3119000, 1283022500) :=
  statsWU_of_cached (by decide) baseStats_48_27 plateStats_48_27 (by decide +kernel)
theorem groupStats_184_48_27 : statsWU 184 48 27 = (100625, 10432500, 3138900, 1304182500) :=
  statsWU_of_cached (by decide) baseStats_48_27 plateStats_48_27 (by decide +kernel)
theorem groupStats_185_48_27 : statsWU 185 48 27 = (101250, 10548125, 3158800, 1325573125) :=
  statsWU_of_cached (by decide) baseStats_48_27 plateStats_48_27 (by decide +kernel)

def baseRank_65_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1109 2246 3417) (quad 5687 8016 10405 13885)) (n (quad 17448 21098 25825 30659) (quad 35602 41607 47739 54000))) (n (n (quad 61305 68754 76349 84967) (quad 93743 102679 112614 122718)) (n (quad 132993 144240 155664 167267) (quad 179812 192539 205450 219271)))) (n (n (n (quad 233277 247472 262543 277803) (quad 293254 309549 326033 342713)) (n (quad 360200 377880 395755 414405) (quad 433245 452285 472061 492031))) (n (n (quad 512199 533071 554134 575400) (quad 597331 619457 641784 664744)) (n (quad 687896 711254 735206 759354) (quad 783706 808620 833727 859043))))) (n (n (n (n (quad 884882 910918 937161 963895) (quad 990823 1017963 1045555 1073345)) (n (quad 1101345 1129765 1158380 1187210) (quad 1216421 1245831 1275454 1305426))) (n (n (quad 1335594 1365980 1396676 1427572) (quad 1458684 1490074 1521661 1553469)) (n (quad 1585516 1617764 1650231 1682905) (quad 1715778 1748838 1782104 1815537)))) (n (n (n (quad 1849156 1882950 1916910 1951025) (quad 1985315 2019740 2054320 2089045)) (n (quad 2123905 2158891 2193994 2229205) (quad 2264516 2299919 2335406 2370970))) (n (n (quad 2406604 2442301 2478055 2513860) (quad 2549710 2585600 2621525 2657480)) (n (quad 2693461 2729464 2765485 2801521) (quad 2837569 2873626 2909690 2945759)))))) (n (n (n (n (n (quad 2981831 3017905 3053980 3090055) (quad 3126130 3162205 3198280 3234355)) (n (quad 3270430 3306505 3342580 3378655) (quad 3414730 3450805 3486880 3522955))) (quadraticTree 4 3559030 36075 0)) (quadraticTree 5 4136230 36075 0)) (quadraticTree 6 5290630 36075 0))) (quadraticTree 8 7599430 36075 0)) (quadraticTree 9 16834630 36075 0))
def tailRank_65_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17390)))) (n (n (n (quad 19566 21937 24515 27309) (quad 30331 33590 37099 40866)) (n (quad 44905 49224 53837 58752) (quad 63984 69540 75435 81677))) (n (n (quad 88280 95252 102608 110355) (quad 118508 127075 136070 145501)) (n (quad 155383 165723 176536 187830) (quad 199619 211911 224721 238056))))) (n (n (n (n (quad 251931 266354 281339 296894) (quad 313034 329766 347105 365059)) (n (quad 383642 402862 422734 443265) (quad 464470 486357 508940 532227))) (n (n (quad 556233 580965 606438 632660) (quad 659645 687401 715943 745278)) (n (quad 775421 806380 838169 870796) (quad 904275 938614 973826 1009920)))) (n (n (n (quad 1046908 1084799 1123605 1163335) (quad 1204000 1245610 1288175 1331705)) (n (quad 1376210 1421699 1468181 1515665) (quad 1564159 1613671 1664209 1715780))) (n (n (quad 1768391 1822049 1876760 1932530) (quad 1989365 2047270 2106250 2166310)) (n (quad 2227454 2289686 2353010 2417429) (quad 2482946 2549564 2617285 2686111)))))) (n (n (n (n (n (quad 2756044 2827085 2899235 2972495) (quad 3046865 3122345 3198935 3276635)) (n (quad 3355445 3435365 3516395 3598535) (quad 3681785 3766145 3851615 3938195))) (quadraticTree 4 4025885 88800 1110)) (quadraticTree 5 5579885 106560 1110)) (quadraticTree 6 9540365 142080 1110))) (quadraticTree 8 20871245 213120 1110)) (quadraticTree 9 111660365 497280 1110))
theorem rank_eq_65_29 : buildWUTables 65 29 = (baseRank_65_29, tailRank_65_29) := by
  decide +kernel
private theorem baseStats_65_29 : tailBase 65 29 = (36075, 1635770, 1339740, 80446880) := by decide +kernel
private theorem plateStats_65_29 : tailPlate 65 29 = (1110, 47675) := by decide +kernel
theorem groupStats_141_65_29 : statsWU 141 65 29 = (121545, 10439180, 5010715, 1029420290) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_142_65_29 : statsWU 142 65 29 = (122655, 10596800, 5058390, 1051802330) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_143_65_29 : statsWU 143 65 29 = (123765, 10755530, 5106065, 1074500720) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_144_65_29 : statsWU 144 65 29 = (124875, 10915370, 5153740, 1097517680) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_145_65_29 : statsWU 145 65 29 = (125985, 11076320, 5201415, 1120855430) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_146_65_29 : statsWU 146 65 29 = (127095, 11238380, 5249090, 1144516190) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_147_65_29 : statsWU 147 65 29 = (128205, 11401550, 5296765, 1168502180) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_148_65_29 : statsWU 148 65 29 = (129315, 11565830, 5344440, 1192815620) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_149_65_29 : statsWU 149 65 29 = (130425, 11731220, 5392115, 1217458730) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_154_65_29 : statsWU 154 65 29 = (135975, 12574820, 5630490, 1345697030) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_155_65_29 : statsWU 155 65 29 = (137085, 12746870, 5678165, 1372364780) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_156_65_29 : statsWU 156 65 29 = (138195, 12920030, 5725840, 1399377740) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_157_65_29 : statsWU 157 65 29 = (139305, 13094300, 5773515, 1426738130) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_158_65_29 : statsWU 158 65 29 = (140415, 13269680, 5821190, 1454448170) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_159_65_29 : statsWU 159 65 29 = (141525, 13446170, 5868865, 1482510080) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_160_65_29 : statsWU 160 65 29 = (142635, 13623770, 5916540, 1510926080) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_161_65_29 : statsWU 161 65 29 = (143745, 13802480, 5964215, 1539698390) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_162_65_29 : statsWU 162 65 29 = (144855, 13982300, 6011890, 1568829230) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_163_65_29 : statsWU 163 65 29 = (145965, 14163230, 6059565, 1598320820) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_168_65_29 : statsWU 168 65 29 = (151515, 15084530, 6297940, 1751267720) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_169_65_29 : statsWU 169 65 29 = (152625, 15272120, 6345615, 1782970430) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_170_65_29 : statsWU 170 65 29 = (153735, 15460820, 6393290, 1815049430) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_171_65_29 : statsWU 171 65 29 = (154845, 15650630, 6440965, 1847506940) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_172_65_29 : statsWU 172 65 29 = (155955, 15841550, 6488640, 1880345180) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_173_65_29 : statsWU 173 65 29 = (157065, 16033580, 6536315, 1913566370) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_174_65_29 : statsWU 174 65 29 = (158175, 16226720, 6583990, 1947172730) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_175_65_29 : statsWU 175 65 29 = (159285, 16420970, 6631665, 1981166480) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_177_65_29 : statsWU 177 65 29 = (161505, 16812800, 6727015, 2050325030) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_179_65_29 : statsWU 179 65 29 = (163725, 17209070, 6822365, 2121059780) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_180_65_29 : statsWU 180 65 29 = (164835, 17408870, 6870040, 2157023780) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_181_65_29 : statsWU 181 65 29 = (165945, 17609780, 6917715, 2193388490) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_182_65_29 : statsWU 182 65 29 = (167055, 17811800, 6965390, 2230156130) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_183_65_29 : statsWU 183 65 29 = (168165, 18014930, 7013065, 2267328920) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_184_65_29 : statsWU 184 65 29 = (169275, 18219170, 7060740, 2304909080) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_185_65_29 : statsWU 185 65 29 = (170385, 18424520, 7108415, 2342898830) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_186_65_29 : statsWU 186 65 29 = (171495, 18630980, 7156090, 2381300390) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_187_65_29 : statsWU 187 65 29 = (172605, 18838550, 7203765, 2420115980) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_188_65_29 : statsWU 188 65 29 = (173715, 19047230, 7251440, 2459347820) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_211_65_29 : statsWU 211 65 29 = (199245, 24153230, 8347965, 3481671140) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_223_65_29 : statsWU 223 65 29 = (212565, 27050330, 8920065, 4111949120) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_235_65_29 : statsWU 235 65 29 = (225885, 30107270, 9492165, 4813675580) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_236_65_29 : statsWU 236 65 29 = (226995, 30369230, 9539840, 4875498140) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_260_65_29 : statsWU 260 65 29 = (253635, 36989270, 10684040, 6521854580) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_261_65_29 : statsWU 261 65 29 = (254745, 37278980, 10731715, 6597468890) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_262_65_29 : statsWU 262 65 29 = (255855, 37569800, 10779390, 6673663730) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_263_65_29 : statsWU 263 65 29 = (256965, 37861730, 10827065, 6750441320) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_264_65_29 : statsWU 264 65 29 = (258075, 38154770, 10874740, 6827803880) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_265_65_29 : statsWU 265 65 29 = (259185, 38448920, 10922415, 6905753630) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_266_65_29 : statsWU 266 65 29 = (260295, 38744180, 10970090, 6984292790) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_267_65_29 : statsWU 267 65 29 = (261405, 39040550, 11017765, 7063423580) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)

def baseRank_66_32 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1154 2339 3556) (quad 5922 8348 10835 14463)) (n (quad 18177 21978 26909 31949) (quad 37099 43365 49760 56285))) (n (n (quad 63909 71679 79596 88592) (quad 97748 107065 117438 127982)) (n (quad 138698 150444 162369 174474) (quad 187580 200870 214345 228789)))) (n (n (n (quad 243419 258236 273988 289926) (quad 306053 323079 340292 357694)) (n (quad 375961 394414 413058 432531) (quad 452191 472042 492688 513520))) (n (n (quad 534545 556329 578300 600464) (quad 623353 646428 669698 693657)) (n (quad 717803 742144 767140 792322) (quad 817701 843699 869884 896266))))) (n (n (n (n (quad 923233 950386 977738 1005639) (quad 1033727 1062014 1090816 1119804)) (n (quad 1148993 1178661 1208516 1238572) (quad 1269073 1299760 1330650 1361949))) (n (n (quad 1393435 1425124 1457188 1489438) (quad 1521893 1554687 1587668 1620854)) (n (quad 1654345 1688022 1721906 1756059) (quad 1790399 1824946 1859728 1894696)))) (n (n (n (quad 1929873 1965249 2000812 2036584) (quad 2072521 2108645 2144945 2181410)) (n (quad 2218030 2254795 2291695 2328721) (quad 2365864 2403115 2440466 2477909))) (n (n (quad 2515436 2553040 2590714 2628451) (quad 2666245 2704090 2741980 2779910)) (n (quad 2817875 2855870 2893891 2931934) (quad 2969995 3008071 3046159 3084256)))))) (n (n (n (n (n (quad 3122360 3160469 3198581 3236695) (quad 3274810 3312925 3351040 3389155)) (n (quad 3427270 3465385 3503500 3541615) (quad 3579730 3617845 3655960 3694075))) (quadraticTree 4 3732190 38115 0)) (quadraticTree 5 4342030 38115 0)) (quadraticTree 6 5561710 38115 0))) (quadraticTree 8 8001070 38115 0)) (quadraticTree 9 17758510 38115 0))
def tailRank_66_32 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24530 27336) (quad 30373 33654 37189 40990)) (n (quad 45068 49435 54101 59079) (quad 64379 70013 75992 82328))) (n (n (quad 89031 96114 103587 111462) (quad 119750 128463 137611 147207)) (n (quad 157261 167785 178790 190288) (quad 202289 214806 227849 241430))))) (n (n (n (n (quad 255560 270251 285513 301359) (quad 317799 334845 352508 370800)) (n (quad 389731 409314 429559 450478) (quad 472082 494383 517391 541119))) (n (n (quad 565577 590777 616730 643448) (quad 670941 699222 728301 758190)) (n (quad 788900 820443 852829 886071) (quad 920179 955165 991040 1027816)))) (n (n (n (quad 1065503 1104114 1143659 1184150) (quad 1225598 1268014 1311409 1355794)) (n (quad 1401179 1447574 1494989 1543433) (quad 1592915 1643444 1695028 1747675))) (n (n (quad 1801393 1856189 1912070 1969043) (quad 2027114 2086289 2146574 2207974)) (n (quad 2270494 2334139 2398913 2464820) (quad 2531864 2600048 2669375 2739848)))))) (n (n (n (n (n (quad 2811469 2884240 2958163 3033239) (quad 3109469 3186854 3265394 3345089)) (n (quad 3425939 3507944 3591104 3675419) (quad 3760889 3847514 3935294 4024229))) (quadraticTree 4 4114319 91245 1155)) (quadraticTree 5 5712839 109725 1155)) (quadraticTree 6 9796919 146685 1155))) (quadraticTree 8 21513239 220605 1155)) (quadraticTree 9 115687319 516285 1155))
theorem rank_eq_66_32 : buildWUTables 66 32 = (baseRank_66_32, tailRank_66_32) := by
  decide +kernel
private theorem baseStats_66_32 : tailBase 66 32 = (38115, 1756370, 1447633, 87737650) := by decide +kernel
private theorem plateStats_66_32 : tailPlate 66 32 = (1155, 50611) := by decide +kernel
theorem groupStats_246_66_32 : statsWU 246 66 32 = (247170, 34368950, 10608224, 5746020280) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_247_66_32 : statsWU 247 66 32 = (248325, 34654235, 10658835, 5816485675) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_253_66_32 : statsWU 253 66 32 = (255255, 36390200, 10962501, 6251365120) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_254_66_32 : statsWU 254 66 32 = (256410, 36683570, 11013112, 6325881100) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_255_66_32 : statsWU 255 66 32 = (257565, 36978095, 11063723, 6400984975) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_256_66_32 : statsWU 256 66 32 = (258720, 37273775, 11114334, 6476679055) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_257_66_32 : statsWU 257 66 32 = (259875, 37570610, 11164945, 6552965650) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_258_66_32 : statsWU 258 66 32 = (261030, 37868600, 11215556, 6629847070) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_259_66_32 : statsWU 259 66 32 = (262185, 38167745, 11266167, 6707325625) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_260_66_32 : statsWU 260 66 32 = (263340, 38468045, 11316778, 6785403625) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_261_66_32 : statsWU 261 66 32 = (264495, 38769500, 11367389, 6864083380) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_262_66_32 : statsWU 262 66 32 = (265650, 39072110, 11418000, 6943367200) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_263_66_32 : statsWU 263 66 32 = (266805, 39375875, 11468611, 7023257395) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_264_66_32 : statsWU 264 66 32 = (267960, 39680795, 11519222, 7103756275) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_265_66_32 : statsWU 265 66 32 = (269115, 39986870, 11569833, 7184866150) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)

def baseRank_67_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1189 2410 3663) (quad 6101 8600 11160 14898)) (n (quad 18723 22635 27715 32905) (quad 38205 44660 51245 57960))) (n (n (quad 65814 73815 81963 91231) (quad 100660 110250 120938 131798)) (n (quad 142830 154935 167220 179685) (quad 193195 206890 220770 235664)))) (n (n (n (quad 250745 266013 282261 298696) (quad 315318 332886 350640 368582)) (n (quad 387435 406474 425701 445805) (quad 466094 486572 507892 529397))) (n (n (quad 551091 573593 596279 619155) (quad 642804 666637 690660 715422)) (n (quad 740367 765503 791343 817366) (quad 843580 870464 897530 924788))))) (n (n (n (n (quad 952681 980756 1009023 1037891) (quad 1066940 1096182 1125990 1155979)) (n (quad 1186161 1216875 1247769 1278857) (quad 1310442 1342207 1374166 1406588))) (n (n (quad 1439189 1471985 1505209 1538612) (quad 1572210 1606202 1640372 1674738)) (n (quad 1709463 1744366 1779465 1814889) (quad 1850490 1886288 1922376 1958641)))) (n (n (n (quad 1995103 2031821 2068715 2105807) (quad 2143120 2180609 2218296 2256170)) (n (quad 2294220 2332435 2370805 2409320) (quad 2447970 2486746 2525639 2564640))) (n (n (quad 2603741 2642934 2682211 2721565) (quad 2760989 2800476 2840020 2879615)) (n (quad 2919255 2958935 2998650 3038395) (quad 3078166 3117959 3157770 3197596)))))) (n (n (n (n (n (quad 3237434 3277281 3317135 3356994) (quad 3396856 3436720 3476585 3516450)) (n (quad 3556315 3596180 3636045 3675910) (quad 3715775 3755640 3795505 3835370))) (quadraticTree 4 3875235 39865 0)) (quadraticTree 5 4513075 39865 0)) (quadraticTree 6 5788755 39865 0))) (quadraticTree 8 8340115 39865 0)) (quadraticTree 9 18545555 39865 0))
def tailRank_67_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27338) (quad 30378 33662 37202 41009)) (n (quad 45095 49471 54149 59140) (quad 64456 70108 76108 82467))) (n (n (quad 89197 96309 103815 111726) (quad 120054 128810 138006 147653)) (n (quad 157763 168347 179417 190984) (quad 203060 215656 228784 242455))))) (n (n (n (n (quad 256681 271473 286843 302802) (quad 319362 336534 354330 372761)) (n (quad 391839 411575 431981 453068) (quad 474848 497332 520532 544459))) (n (n (quad 569125 594541 620719 647670) (quad 675406 703938 733278 763437)) (n (quad 794427 826259 858945 892496) (quad 926924 962240 998456 1035583)))) (n (n (n (quad 1073633 1112617 1152547 1193434) (quad 1235290 1278126 1321954 1366785)) (n (quad 1412630 1459500 1507405 1556355) (quad 1606360 1657429 1709571 1762795))) (n (n (quad 1817109 1872521 1929039 1986670) (quad 2045421 2105299 2166310 2228460)) (n (quad 2291755 2356200 2421800 2488560) (quad 2556484 2625576 2695840 2767279)))))) (n (n (n (n (n (quad 2839896 2913694 2988675 3064841) (quad 3142194 3220735 3300465 3381385)) (n (quad 3463495 3546795 3631285 3716965) (quad 3803835 3891895 3981145 4071585))) (quadraticTree 4 4163215 92820 1190)) (quadraticTree 5 5791135 111860 1190)) (quadraticTree 6 9960895 149940 1190))) (quadraticTree 8 21956095 226100 1190)) (quadraticTree 9 118679295 530740 1190))
theorem rank_eq_67_35 : buildWUTables 67 35 = (baseRank_67_35, tailRank_67_35) := by
  decide +kernel
private theorem baseStats_67_35 : tailBase 67 35 = (39865, 1865325, 1538075, 94607975) := by decide +kernel
private theorem plateStats_67_35 : tailPlate 67 35 = (1190, 52955) := by decide +kernel
theorem groupStats_246_67_35 : statsWU 246 67 35 = (254065, 35387625, 11069975, 5919170075) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_247_67_35 : statsWU 247 67 35 = (255255, 35681555, 11122930, 5991770785) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_248_67_35 : statsWU 248 67 35 = (256445, 35976675, 11175885, 6064960545) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_249_67_35 : statsWU 249 67 35 = (257635, 36272985, 11228840, 6138741735) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_250_67_35 : statsWU 250 67 35 = (258825, 36570485, 11281795, 6213116735) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_251_67_35 : statsWU 251 67 35 = (260015, 36869175, 11334750, 6288087925) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_252_67_35 : statsWU 252 67 35 = (261205, 37169055, 11387705, 6363657685) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_253_67_35 : statsWU 253 67 35 = (262395, 37470125, 11440660, 6439828395) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_254_67_35 : statsWU 254 67 35 = (263585, 37772385, 11493615, 6516602435) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_255_67_35 : statsWU 255 67 35 = (264775, 38075835, 11546570, 6593982185) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_256_67_35 : statsWU 256 67 35 = (265965, 38380475, 11599525, 6671970025) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_257_67_35 : statsWU 257 67 35 = (267155, 38686305, 11652480, 6750568335) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_258_67_35 : statsWU 258 67 35 = (268345, 38993325, 11705435, 6829779495) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_259_67_35 : statsWU 259 67 35 = (269535, 39301535, 11758390, 6909605885) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_260_67_35 : statsWU 260 67 35 = (270725, 39610935, 11811345, 6990049885) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_261_67_35 : statsWU 261 67 35 = (271915, 39921525, 11864300, 7071113875) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_262_67_35 : statsWU 262 67 35 = (273105, 40233305, 11917255, 7152800235) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_263_67_35 : statsWU 263 67 35 = (274295, 40546275, 11970210, 7235111345) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)

def baseRank_85_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1885 3809 5776) (quad 9620 13543 17546 23418)) (n (quad 29404 35506 43465 51571) (quad 59826 69923 80197 90650))) (n (n (quad 102927 115408 128095 142585) (quad 157303 172251 188978 205954)) (n (quad 223181 242160 261406 280921) (quad 302158 323677 345480 368972)))) (n (n (n (quad 392758 416840 442575 468613) (quad 494956 522913 551179 579756)) (n (quad 609905 640366 671142 703446) (quad 736065 769001 803422 838158))) (n (n (quad 873215 909710 946523 983656) (quad 1022184 1061028 1100196 1140711)) (n (quad 1181545 1222702 1265163 1307941) (quad 1351046 1395407 1440088 1485095))))) (n (n (n (n (quad 1531315 1577853 1624721 1672754) (quad 1721108 1769791 1819596 1869720)) (n (quad 1920177 1971708 2023561 2075746) (quad 2128962 2182498 2236370 2291225))) (n (n (quad 2346403 2401916 2458369 2515143) (quad 2572256 2630261 2688590 2747257)) (n (quad 2806773 2866611 2926791 2987772) (quad 3049078 3110725 3173130 3235858)))) (n (n (n (quad 3298931 3362714 3426823 3491276) (quad 3556396 3621840 3687632 3754043)) (n (quad 3820781 3887866 3955527 4023513) (quad 4091850 4160715 4229908 4299451))) (n (n (quad 4369479 4439833 4510541 4581686) (quad 4653160 4724987 4797208 4869756)) (n (quad 4942661 5015912 5089493 5163430) (quad 5237670 5312239 5387122 5462307)))))) (n (n (n (n (n (quad 5537779 5613565 5689611 5765944) (quad 5842550 5919416 5996529 6073876)) (n (quad 6151445 6229224 6307201 6385365) (quad 6463705 6542210 6620870 6699675))) (n (n (quad 6778615 6857681 6936864 7016155) (quad 7095546 7175029 7254596 7334240)) (n (quad 7413954 7493731 7573565 7653450) (quad 7733380 7813350 7893355 7973390)))) (n (n (n (quad 8053451 8133534 8213635 8293751) (quad 8373879 8454016 8534160 8614309)) (n (quad 8694461 8774615 8854770 8934925) (quad 9015080 9095235 9175390 9255545))) (quadraticTree 4 9335700 80155 0))) (quadraticTree 6 10618180 80155 0))) (quadraticTree 8 15748100 80155 0)) (quadraticTree 9 36267780 80155 0))
def tailRank_85_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54284 59337) (quad 64732 70484 76606 83114))) (n (n (quad 90020 97341 105089 113281) (quad 121929 131050 140656 150764)) (n (quad 161386 172539 184235 196491) (quad 209319 222736 236754 251390))))) (n (n (n (n (quad 266656 282569 299141 316389) (quad 334325 352966 372324 392416)) (n (quad 413254 434855 457231 480399) (quad 504371 529164 554790 581266))) (n (n (quad 608604 636821 665929 695945) (quad 726881 758754 791576 825364)) (n (quad 860130 895891 932659 970451) (quad 1009279 1049160 1090106 1132134)))) (n (n (n (quad 1175256 1219489 1264845 1311341) (quad 1358989 1407806 1457804 1509000)) (n (quad 1561406 1615039 1669911 1726039) (quad 1783435 1842116 1902094 1963386))) (n (n (quad 2026004 2089965 2155281 2221969) (quad 2290041 2359514 2430400 2502716)) (n (quad 2576474 2651691 2728379 2806555) (quad 2886231 2967423 3050144 3134409)))))) (n (n (n (n (n (quad 3220231 3307625 3396604 3487182) (quad 3579373 3673190 3768646 3865754)) (n (quad 3964526 4064974 4167110 4270945) (quad 4376490 4483756 4592753 4703491))) (n (n (quad 4815980 4930229 5046247 5164043) (quad 5283625 5405001 5528179 5653166)) (n (quad 5779969 5908595 6039050 6171340) (quad 6305471 6441448 6579276 6718960)))) (n (n (n (quad 6860504 7003912 7149188 7296335) (quad 7445356 7596254 7749031 7903689)) (n (quad 8060230 8218655 8378965 8541161) (quad 8705243 8871211 9039065 9208805))) (quadraticTree 4 9380431 173512 1886))) (quadraticTree 6 12382943 203688 1886))) (quadraticTree 8 29221151 324392 1886)) (quadraticTree 9 173824543 807208 1886))
theorem rank_eq_85_40 : buildWUTables 85 40 = (baseRank_85_40, tailRank_85_40) := by
  decide +kernel
private theorem baseStats_85_40 : tailBase 85 40 = (80155, 4771580, 3925340, 307672610) := by decide +kernel
private theorem plateStats_85_40 : tailPlate 85 40 = (1886, 106395) := by decide +kernel
theorem groupStats_251_85_40 : statsWU 251 85 40 = (395117, 57685196, 21693305, 9929131786) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_252_85_40 : statsWU 252 85 40 = (397003, 58160468, 21799700, 10048900330) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_253_85_40 : statsWU 253 85 40 = (398889, 58637626, 21906095, 10169621304) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_254_85_40 : statsWU 254 85 40 = (400775, 59116670, 22012490, 10291298480) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_255_85_40 : statsWU 255 85 40 = (402661, 59597600, 22118885, 10413935630) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_256_85_40 : statsWU 256 85 40 = (404547, 60080416, 22225280, 10537536526) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_257_85_40 : statsWU 257 85 40 = (406433, 60565118, 22331675, 10662104940) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_258_85_40 : statsWU 258 85 40 = (408319, 61051706, 22438070, 10787644644) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_259_85_40 : statsWU 259 85 40 = (410205, 61540180, 22544465, 10914159410) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_269_85_40 : statsWU 269 85 40 = (429065, 66528650, 23608415, 12233765320) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_270_85_40 : statsWU 270 85 40 = (430951, 67037870, 23714810, 12371254720) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_271_85_40 : statsWU 271 85 40 = (432837, 67548976, 23821205, 12509764446) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_272_85_40 : statsWU 272 85 40 = (434723, 68061968, 23927600, 12649298270) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_275_85_40 : statsWU 275 85 40 = (440381, 69612260, 24246785, 13074082050) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_276_85_40 : statsWU 276 85 40 = (442267, 70132796, 24353180, 13217749986) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_277_85_40 : statsWU 277 85 40 = (444153, 70655218, 24459575, 13362460880) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_278_85_40 : statsWU 278 85 40 = (446039, 71179526, 24565970, 13508218504) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_279_85_40 : statsWU 279 85 40 = (447925, 71705720, 24672365, 13655026630) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_280_85_40 : statsWU 280 85 40 = (449811, 72233800, 24778760, 13802889030) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_281_85_40 : statsWU 281 85 40 = (451697, 72763766, 24885155, 13951809476) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_282_85_40 : statsWU 282 85 40 = (453583, 73295618, 24991550, 14101791740) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_283_85_40 : statsWU 283 85 40 = (455469, 73829356, 25097945, 14252839594) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_284_85_40 : statsWU 284 85 40 = (457355, 74364980, 25204340, 14404956810) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_285_85_40 : statsWU 285 85 40 = (459241, 74902490, 25310735, 14558147160) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_286_85_40 : statsWU 286 85 40 = (461127, 75441886, 25417130, 14712414416) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_287_85_40 : statsWU 287 85 40 = (463013, 75983168, 25523525, 14867762350) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_289_85_40 : statsWU 289 85 40 = (466785, 77071390, 25736315, 15181715340) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_290_85_40 : statsWU 290 85 40 = (468671, 77618330, 25842710, 15340327940) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_291_85_40 : statsWU 291 85 40 = (470557, 78167156, 25949105, 15500036306) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_292_85_40 : statsWU 292 85 40 = (472443, 78717868, 26055500, 15660844210) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_293_85_40 : statsWU 293 85 40 = (474329, 79270466, 26161895, 15822755424) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_294_85_40 : statsWU 294 85 40 = (476215, 79824950, 26268290, 15985773720) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_295_85_40 : statsWU 295 85 40 = (478101, 80381320, 26374685, 16149902870) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_299_85_40 : statsWU 299 85 40 = (485645, 82625660, 26800265, 16817603450) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)

def baseRank_86_43 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1935 3912 5930) (quad 9879 13909 18018 24051)) (n (quad 30201 36465 44643 52971) (quad 61445 71820 82375 93105))) (n (n (quad 105720 118542 131565 146454) (quad 161574 176918 194106 211546)) (n (quad 229230 248733 268506 288540) (quad 310365 332475 354860 379005)))) (n (n (n (quad 403447 428175 454629 481389) (quad 508443 537186 566241 595595)) (n (quad 626598 657916 689535 722760) (quad 756300 790141 825544 861262))) (n (n (quad 897281 934818 972670 1010823) (quad 1050450 1090392 1130635 1172308)) (n (quad 1214296 1256585 1300260 1344250) (quad 1388541 1434174 1480122 1526371))))) (n (n (n (n (quad 1573918 1621780 1669943 1719360) (quad 1769092 1819125 1870368 1921926)) (n (quad 1973785 2026810 2080150 2133791) (quad 2188554 2243632 2299011 2355468))) (n (n (quad 2412240 2469313 2527420 2585842) (quad 2644565 2704278 2764306 2824635)) (n (quad 2885910 2947500 3009391 3072184) (quad 3135292 3198701 3262968 3327550)))) (n (n (n (quad 3392433 3458130 3524142 3590455) (quad 3657538 3724936 3792635 3861060)) (n (quad 3929800 3998841 4068564 4138602) (quad 4208941 4279918 4351210 4422803))) (n (n (quad 4494990 4567492 4640295 4713648) (quad 4787316 4861285 4935760 5010550)) (n (quad 5085641 5161194 5237062 5313231) (quad 5389818 5466720 5543923 5621500)))))) (n (n (n (n (n (quad 5699392 5777585 5856108 5934946) (quad 6014085 6093511 6173210 6253169)) (n (quad 6333375 6413815 6494477 6575349) (quad 6656419 6737676 6819109 6900707))) (n (n (quad 6982460 7064358 7146391 7228550) (quad 7310826 7393210 7475694 7558270)) (n (quad 7640930 7723667 7806474 7889344) (quad 7972271 8055249 8138272 8221335)))) (n (n (n (quad 8304433 8387561 8470715 8553891) (quad 8637085 8720294 8803515 8886745)) (n (quad 8969982 9053224 9136469 9219716) (quad 9302964 9386212 9469460 9552708))) (quadraticTree 4 9635956 83248 0))) (quadraticTree 6 10967924 83248 0))) (quadraticTree 8 16295796 83248 0)) (quadraticTree 9 37607284 83248 0))
def tailRank_86_43 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70499 76632 83154))) (n (n (quad 90079 97422 105198 113421) (quad 122106 131268 140921 151080)) (n (quad 161760 172975 184740 197070) (quad 209979 223482 237594 252329))))) (n (n (n (n (quad 267702 283728 300421 317796) (quad 335868 354651 374160 394410)) (n (quad 415415 437190 459750 483109) (quad 507282 532284 558129 584832))) (n (n (quad 612408 640871 670236 700518) (quad 731731 763890 797010 831105)) (n (quad 866190 902280 939389 977532) (quad 1016724 1056979 1098312 1140738)))) (n (n (n (quad 1184271 1228926 1274718 1321661) (quad 1369770 1419060 1469545 1521240)) (n (quad 1574160 1628319 1683732 1740414) (quad 1798379 1857642 1918218 1980121))) (n (n (quad 2043366 2107968 2173941 2241300) (quad 2310060 2380235 2451840 2524890)) (n (quad 2599399 2675382 2752854 2831829) (quad 2912322 2994348 3077921 3163056)))))) (n (n (n (n (n (quad 3249768 3338071 3427980 3519510) (quad 3612675 3707489 3803966 3902119)) (n (quad 4001961 4103505 4206763 4311747) (quad 4418469 4526940 4637171 4749173))) (n (n (quad 4862956 4978530 5095905 5215090) (quad 5336094 5458926 5583594 5710106)) (n (quad 5838470 5968693 6100782 6234744) (quad 6370585 6508311 6647928 6789441)))) (n (n (n (quad 6932855 7078175 7225405 7374549) (quad 7525611 7678594 7833501 7990335)) (n (quad 8149098 8309792 8472419 8636980) (quad 8803476 8971908 9142276 9314580))) (quadraticTree 4 9488820 176176 1936))) (quadraticTree 6 12539956 207152 1936))) (quadraticTree 8 29700660 331056 1936)) (quadraticTree 9 177642036 826672 1936))
theorem rank_eq_86_43 : buildWUTables 86 43 = (baseRank_86_43, tailRank_86_43) := by
  decide +kernel
private theorem baseStats_86_43 : tailBase 86 43 = (83248, 5015692, 4134966, 327268700) := by decide +kernel
private theorem plateStats_86_43 : tailPlate 86 43 = (1936, 110682) := by decide +kernel
theorem groupStats_269_86_43 : statsWU 269 86 43 = (439472, 68245452, 24500454, 12555548060) :=
  statsWU_of_cached (by decide) baseStats_86_43 plateStats_86_43 (by decide +kernel)
theorem groupStats_270_86_43 : statsWU 270 86 43 = (441408, 68768172, 24611136, 12696682460) :=
  statsWU_of_cached (by decide) baseStats_86_43 plateStats_86_43 (by decide +kernel)
theorem groupStats_271_86_43 : statsWU 271 86 43 = (443344, 69292828, 24721818, 12838864236) :=
  statsWU_of_cached (by decide) baseStats_86_43 plateStats_86_43 (by decide +kernel)
theorem groupStats_272_86_43 : statsWU 272 86 43 = (445280, 69819420, 24832500, 12982097260) :=
  statsWU_of_cached (by decide) baseStats_86_43 plateStats_86_43 (by decide +kernel)
theorem groupStats_273_86_43 : statsWU 273 86 43 = (447216, 70347948, 24943182, 13126385404) :=
  statsWU_of_cached (by decide) baseStats_86_43 plateStats_86_43 (by decide +kernel)
theorem groupStats_274_86_43 : statsWU 274 86 43 = (449152, 70878412, 25053864, 13271732540) :=
  statsWU_of_cached (by decide) baseStats_86_43 plateStats_86_43 (by decide +kernel)
theorem groupStats_275_86_43 : statsWU 275 86 43 = (451088, 71410812, 25164546, 13418142540) :=
  statsWU_of_cached (by decide) baseStats_86_43 plateStats_86_43 (by decide +kernel)

def baseRank_87_46 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1979 4000 6063) (quad 10101 14220 18420 24588)) (n (quad 30873 37275 45635 54145) (quad 62805 73410 84195 95160))) (n (n (quad 108054 121155 134463 149681) (quad 165130 180810 198378 216198)) (n (quad 234270 254205 274410 294885) (quad 317195 339790 362670 387354)))) (n (n (n (quad 412335 437613 464661 492015) (quad 519675 549068 578773 608790)) (n (quad 640500 672525 704865 738855) (quad 773160 807781 844007 880548))) (n (n (quad 917405 955823 994555 1033604) (quad 1074169 1115048 1156244 1198912)) (n (quad 1241893 1285192 1329918 1374957) (quad 1420314 1467054 1514106 1561477))))) (n (n (n (n (quad 1610186 1659207 1708547 1759181) (quad 1810126 1861391 1913905 1966730)) (n (quad 2019875 2074225 2128885 2183866) (quad 2240007 2296458 2353230 2411118))) (n (n (quad 2469315 2527834 2587424 2647323) (quad 2707544 2768792 2830348 2892227)) (n (quad 2955088 3018257 3081749 3146179) (quad 3210916 3275977 3341931 3408192)))) (n (n (n (quad 3474777 3542211 3609951 3678016) (quad 3746885 3816060 3885560 3955820)) (n (quad 4026385 4097276 4168882 4240793) (quad 4313030 4385938 4459150 4532689))) (n (n (quad 4606854 4681323 4756119 4831497) (quad 4907178 4983187 5059733 5136582)) (n (quad 5213759 5291429 5369401 5447702) (quad 5526451 5605502 5684882 5764666)))))) (n (n (n (n (n (quad 5844751 5925166 6005940 6087015) (quad 6168420 6250140 6332161 6414469)) (n (quad 6497050 6579891 6662979 6746301) (quad 6829845 6913599 6997551 7081690))) (n (n (quad 7166005 7250485 7335120 7419900) (quad 7504815 7589856 7675014 7760280)) (n (quad 7845646 7931104 8016646 8102265) (quad 8187954 8273706 8359515 8445375)))) (n (n (n (quad 8531280 8617225 8703205 8789215) (quad 8875251 8961309 9047385 9133476)) (n (quad 9219579 9305691 9391810 9477934) (quad 9564061 9650190 9736320 9822450))) (quadraticTree 4 9908580 86130 0))) (quadraticTree 6 11286660 86130 0))) (quadraticTree 8 16798980 86130 0)) (quadraticTree 9 38848260 86130 0))
def tailRank_87_46 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70499 76633 83156))) (n (n (quad 90083 97429 105209 113437) (quad 122129 131299 140962 151133)) (n (quad 161827 173058 184842 197193) (quad 210126 223656 237798 252566))))) (n (n (n (n (quad 267976 284042 300779 318202) (quad 336326 355165 374735 395050)) (n (quad 416125 437975 460615 484059) (quad 508323 533421 559368 586179))) (n (n (quad 613869 642452 671944 702359) (quad 733712 766018 799292 833548)) (n (quad 868802 905068 942361 980696) (quad 1020088 1060551 1102101 1144752)))) (n (n (n (quad 1188519 1233417 1279461 1326665) (quad 1375045 1424615 1475390 1527385)) (n (quad 1580615 1635094 1690838 1747861) (quad 1806178 1865804 1926754 1989042))) (n (n (quad 2052684 2117694 2184087 2251878) (quad 2321082 2391713 2463787 2537318)) (n (quad 2612321 2688811 2766803 2846311) (quad 2927351 3009937 3094084 3179807)))))) (n (n (n (n (n (quad 3267121 3356040 3446580 3538755) (quad 3632580 3728070 3825239 3924101)) (n (quad 4024670 4126959 4230981 4336749) (quad 4444275 4553571 4664649 4777520))) (n (n (quad 4892195 5008685 5127000 5247150) (quad 5369145 5492994 5618706 5746290)) (n (quad 5875754 6007106 6140354 6275505) (quad 6412566 6551544 6692445 6835275)))) (n (n (n (quad 6980040 7126745 7275395 7425995) (quad 7578549 7733061 7889535 8047974)) (n (quad 8208381 8370759 8535110 8701436) (quad 8869739 9040020 9212280 9386520))) (quadraticTree 4 9562740 178200 1980))) (quadraticTree 6 12651540 209880 1980))) (quadraticTree 8 30075540 336600 1980)) (quadraticTree 9 180872340 843480 1980))
theorem rank_eq_87_46 : buildWUTables 87 46 = (baseRank_87_46, tailRank_87_46) := by
  decide +kernel
private theorem baseStats_87_46 : tailBase 87 46 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_46 : tailPlate 87 46 = (1980, 114510) := by decide +kernel
theorem groupStats_264_87_46 : statsWU 264 87 46 = (438570, 67103520, 24710730, 12132360570) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_265_87_46 : statsWU 265 87 46 = (440550, 67628220, 24825240, 12271406070) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_266_87_46 : statsWU 266 87 46 = (442530, 68154900, 24939750, 12411502950) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_267_87_46 : statsWU 267 87 46 = (444510, 68683560, 25054260, 12552655170) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_268_87_46 : statsWU 268 87 46 = (446490, 69214200, 25168770, 12694866690) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_269_87_46 : statsWU 269 87 46 = (448470, 69746820, 25283280, 12838141470) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_270_87_46 : statsWU 270 87 46 = (450450, 70281420, 25397790, 12982483470) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_271_87_46 : statsWU 271 87 46 = (452430, 70818000, 25512300, 13127896650) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_272_87_46 : statsWU 272 87 46 = (454410, 71356560, 25626810, 13274384970) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_273_87_46 : statsWU 273 87 46 = (456390, 71897100, 25741320, 13421952390) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_274_87_46 : statsWU 274 87 46 = (458370, 72439620, 25855830, 13570602870) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_275_87_46 : statsWU 275 87 46 = (460350, 72984120, 25970340, 13720340370) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_276_87_46 : statsWU 276 87 46 = (462330, 73530600, 26084850, 13871168850) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_277_87_46 : statsWU 277 87 46 = (464310, 74079060, 26199360, 14023092270) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_278_87_46 : statsWU 278 87 46 = (466290, 74629500, 26313870, 14176114590) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_279_87_46 : statsWU 279 87 46 = (468270, 75181920, 26428380, 14330239770) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_280_87_46 : statsWU 280 87 46 = (470250, 75736320, 26542890, 14485471770) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_281_87_46 : statsWU 281 87 46 = (472230, 76292700, 26657400, 14641814550) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_282_87_46 : statsWU 282 87 46 = (474210, 76851060, 26771910, 14799272070) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_283_87_46 : statsWU 283 87 46 = (476190, 77411400, 26886420, 14957848290) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_284_87_46 : statsWU 284 87 46 = (478170, 77973720, 27000930, 15117547170) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_285_87_46 : statsWU 285 87 46 = (480150, 78538020, 27115440, 15278372670) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_286_87_46 : statsWU 286 87 46 = (482130, 79104300, 27229950, 15440328750) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_287_87_46 : statsWU 287 87 46 = (484110, 79672560, 27344460, 15603419370) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)

def baseRank_104_48 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2792 5631 8524) (quad 14198 19970 25841 34485)) (n (quad 43270 52201 63890 75764) (quad 87825 102629 117657 132912))) (n (n (quad 150891 169131 187635 208841) (quad 230342 252141 276617 301419)) (n (quad 326550 354330 382464 410955) (quad 442064 473552 505422 539876)))) (n (n (n (quad 574731 609990 647796 686022) (quad 724671 765827 807419 849450)) (n (quad 893945 938889 984285 1032099) (quad 1080372 1129107 1180211 1231781))) (n (n (quad 1283820 1338176 1393003 1448304) (quad 1505870 1563910 1622430 1683160)) (n (quad 1744369 1806060 1869909 1934237) (quad 1999053 2065969 2133369 2201256))))) (n (n (n (n (quad 2271191 2341607 2412516 2485413) (quad 2558796 2632670 2708480 2784773)) (n (quad 2861563 2940229 3019383 3099032) (quad 3180505 3262463 3344922 3429145))) (n (n (quad 3513858 3599070 3685994 3773405) (quad 3861321 3950889 4040949 4131512)) (n (quad 4223675 4316327 4409488 4504189) (quad 4599384 4695086 4792276 4889957)))) (n (n (n (quad 4988151 5087773 5187891 5288520) (quad 5390525 5493023 5596038 5700369)) (n (quad 5805198 5910542 6017150 6124253) (quad 6231877 6340705 6450033 6559880))) (n (n (quad 6670879 6782375 6894396 7007509) (quad 7121124 7235262 7350440 7466117)) (n (quad 7582323 7699509 7817199 7935416) (quad 8054561 8174207 8294386 8415433)))))) (n (n (n (n (n (quad 8536986 8659070 8781970 8905373) (quad 9029313 9154009 9279213 9404952)) (n (quad 9531395 9658343 9785832 9913965) (quad 10042608 10171790 10301564 10431845))) (n (n (quad 10562671 10694029 10825899 10958312) (quad 11091205 11224608 11358503 11492876)) (n (quad 11627708 11763031 11898781 12034989) (quad 12171638 12308713 12446196 12584120)))) (n (n (n (quad 12722420 12861128 13000228 13139704) (quad 13279540 13419721 13560232 13701058)) (n (quad 13842185 13983599 14125286 14267233) (quad 14409427 14551855 14694505 14837365))) (n (n (quad 14980423 15123668 15267089 15410675) (quad 15554416 15698302 15842323 15986470)) (n (quad 16130734 16275106 16419578 16564142) (quad 16708790 16853515 16998310 17143168))))) (n (n (n (n (quad 17288083 17433049 17578060 17723111) (quad 17868197 18013313 18158455 18303619)) (n (quad 18448801 18593998 18739207 18884425) (quad 19029650 19174880 19320113 19465348))) (quadraticTree 4 19610584 145236 0)) (quadraticTree 5 21934360 145236 0)))) (quadraticTree 8 26581912 145236 0)) (quadraticTree 9 63762328 145236 0))
def tailRank_104_48 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105263 113523) (quad 122257 131483 141216 151475)) (n (quad 162275 173635 185570 198100) (quad 211239 225008 239421 254499))))) (n (n (n (n (quad 270256 286714 303886 321794) (quad 340452 359881 380095 401116)) (n (quad 422957 445640 469179 493595) (quad 518902 545122 572268 600362))) (n (n (quad 629418 659457 690493 722548) (quad 755635 789776 824985 861283)) (n (quad 898684 937210 976874 1017698) (quad 1059696 1102889 1147291 1192924)))) (n (n (n (quad 1239801 1287944 1337367 1388091) (quad 1440130 1493506 1548232 1604330)) (n (quad 1661814 1720705 1781017 1842772) (quad 1905983 1970672 2036853 2104547))) (n (n (quad 2173768 2244538 2316870 2390786) (quad 2466300 2543433 2622199 2702620)) (n (quad 2784709 2868488 2953971 3041179) (quad 3130126 3220834 3313316 3407594)))))) (n (n (n (n (n (quad 3503682 3601601 3701365 3802996) (quad 3906507 4011920 4119249 4228515)) (n (quad 4339732 4452922 4568098 4685282) (quad 4804488 4925737 5049043 5174428))) (n (n (quad 5301905 5431496 5563215 5697083) (quad 5833114 5971329 6111742 6254373)) (n (quad 6399237 6546353 6695736 6847405) (quad 7001375 7157664 7316288 7477264)))) (n (n (n (quad 7640608 7806337 7974467 8145014) (quad 8317994 8493422 8671313 8851682)) (n (quad 9034543 9219910 9407797 9598217) (quad 9791183 9986708 10184804 10385483))) (n (n (quad 10588757 10794637 11003134 11214259) (quad 11428022 11644433 11863502 12085238)) (n (quad 12309650 12536747 12766537 12999028) (quad 13234228 13472144 13712783 13956152))))) (n (n (n (n (quad 14202257 14451104 14702699 14957047) (quad 15214153 15474022 15736658 16002065)) (n (quad 16270247 16541207 16814948 17091473) (quad 17370784 17652883 17937772 18225452))) (quadraticTree 4 18515924 293265 2793)) (quadraticTree 5 23543324 337953 2793)))) (quadraticTree 8 35743148 427329 2793)) (quadraticTree 9 236302892 1142337 2793))
theorem rank_eq_104_48 : buildWUTables 104 48 = (baseRank_104_48, tailRank_104_48) := by
  decide +kernel
private theorem baseStats_104_48 : tailBase 104 48 = (145236, 10598504, 8704164, 837337676) := by decide +kernel
private theorem plateStats_104_48 : tailPlate 104 48 = (2793, 192668) := by decide +kernel
theorem groupStats_278_104_48 : statsWU 278 104 48 = (634011, 103954529, 42421064, 19915692251) :=
  statsWU_of_cached (by decide) baseStats_104_48 plateStats_104_48 (by decide +kernel)
theorem groupStats_279_104_48 : statsWU 279 104 48 = (636804, 104733776, 42613732, 20133102164) :=
  statsWU_of_cached (by decide) baseStats_104_48 plateStats_104_48 (by decide +kernel)
theorem groupStats_332_104_48 : statsWU 332 104 48 = (784833, 150030650, 52825136, 34028584394) :=
  statsWU_of_cached (by decide) baseStats_104_48 plateStats_104_48 (by decide +kernel)

def baseRank_105_51 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2859 5768 8729) (quad 14543 20456 26469 35327)) (n (quad 44330 53478 65460 77630) (quad 89987 105164 120569 136200))) (n (n (quad 154634 173333 192294 214038) (quad 236081 258419 283517 308945)) (n (quad 334698 363185 392030 421227) (quad 453129 485414 518075 553409)))) (n (n (n (quad 589148 625284 664058 703256) (quad 742869 785082 827735 870818)) (n (quad 916460 962555 1009092 1058144) (quad 1107659 1157625 1210059 1262963))) (n (n (quad 1316324 1372103 1428356 1485069) (quad 1544147 1603701 1663716 1726043)) (n (quad 1788846 1852112 1917634 1983634) (quad 2050096 2118761 2187903 2257509))))) (n (n (n (n (quad 2329262 2401494 2474189 2548978) (quad 2624245 2699977 2777747 2855997)) (n (quad 2934711 3015410 3096588 3178232) (quad 3261805 3345859 3430378 3516773))) (n (n (quad 3603648 3690990 3780152 3869796) (quad 3959906 4051783 4144141 4236967)) (n (quad 4331504 4426524 4522011 4619156) (quad 4716783 4814879 4914577 5014759)))) (n (n (n (quad 5115409 5217608 5320290 5423442) (quad 5528087 5633217 5738816 5845855)) (n (quad 5953378 6061372 6170750 6280614) (quad 6390948 6502613 6614763 6727385))) (n (n (quad 6841282 6955666 7070521 7186598) (quad 7303161 7420197 7538399 7657089)) (n (quad 7776251 7896526 8017288 8138524) (quad 8260817 8383599 8506854 8631113)))))) (n (n (n (n (n (quad 8755860 8881082 9007252 9133912) (quad 9261046 9389075 9517593 9646587)) (n (quad 9776420 9906744 10037543 10169128) (quad 10301203 10433755 10567037 10700811))) (n (n (quad 10835061 10969988 11105406 11241302) (quad 11377819 11514829 11652316 11790371)) (n (quad 11928918 12067944 12207482 12347514) (quad 12488024 12628993 12770456 12912344)))) (n (n (n (quad 13054691 13197480 13340694 13484316) (quad 13628330 13772720 13917470 14062565)) (n (quad 14207990 14353730 14499771 14646099) (quad 14792700 14939561 15086669 15234011))) (n (n (quad 15381575 15529349 15677321 15825480) (quad 15973815 16122315 16270970 16419770)) (n (quad 16568705 16717766 16866944 17016230) (quad 17165616 17315094 17464656 17614295))))) (n (n (n (n (quad 17764004 17913776 18063605 18213485) (quad 18363410 18513375 18663375 18813405)) (n (quad 18963461 19113539 19263635 19413746) (quad 19563869 19714001 19864140 20014284))) (n (n (quad 20164431 20314580 20464730 20614880) (quad 20765030 20915180 21065330 21215480)) (n (quad 21365630 21515780 21665930 21816080) (quad 21966230 22116380 22266530 22416680)))) (quadraticTree 5 22566830 150150 0)))) (quadraticTree 8 27371630 150150 0)) (quadraticTree 9 65810030 150150 0))
def tailRank_105_51 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131498 141243 151517)) (n (quad 162339 173725 185695 198265) (quad 211454 225279 239759 254910))))) (n (n (n (n (quad 270752 287301 304576 322594) (quad 341374 360932 381288 402458)) (n (quad 424461 447314 471036 495643) (quad 521155 547588 574961 603291))) (n (n (quad 632597 662895 694205 726543) (quad 759928 794377 829909 866540)) (n (quad 904290 943175 983214 1024424) (quad 1066824 1110430 1155262 1201336)))) (n (n (n (quad 1248671 1297284 1347194 1398417) (quad 1450973 1504878 1560151 1616809)) (n (quad 1674871 1734353 1795275 1857653) (quad 1921506 1986851 2053707 2122090))) (n (n (quad 2192020 2263513 2336588 2411262) (quad 2487554 2565480 2645060 2726310)) (n (quad 2809249 2893894 2980264 3068375) (quad 3158247 3249896 3343341 3438599)))))) (n (n (n (n (n (quad 3535689 3634627 3735433 3838123) (quad 3942716 4049229 4157681 4268088)) (n (quad 4380470 4494843 4611226 4729636) (quad 4850092 4972610 5097210 5223908))) (n (n (quad 5352723 5483672 5616774 5752045) (quad 5889505 6029170 6171059 6315189)) (n (quad 6461579 6610245 6761207 6914481) (quad 7070086 7228039 7388358 7551060)))) (n (n (n (quad 7716163 7883684 8053640 8226048) (quad 8400924 8578284 8758144 8940519)) (n (quad 9125424 9312874 9502883 9695465) (quad 9890634 10088403 10288785 10491793))) (n (n (quad 10697439 10905735 11116693 11330324) (quad 11546639 11765649 11987364 12211794)) (n (quad 12438949 12668838 12901470 13136854) (quad 13374998 13615910 13859598 14106069))))) (n (n (n (n (quad 14355330 14607388 14862249 15119919) (quad 15380404 15643709 15909839 16178799)) (n (quad 16450593 16725225 17002699 17283018) (quad 17566185 17852203 18141074 18432800))) (n (n (quad 18727383 19024824 19325124 19628284) (quad 19934304 20243184 20554924 20869524)) (n (quad 21186984 21507304 21830484 22156524) (quad 22485424 22817184 23151804 23489284)))) (quadraticTree 5 23829624 343200 2860)))) (quadraticTree 8 36230584 434720 2860)) (quadraticTree 9 240869304 1166880 2860))
theorem rank_eq_105_51 : buildWUTables 105 51 = (baseRank_105_51, tailRank_105_51) := by
  decide +kernel
private theorem baseStats_105_51 : tailBase 105 51 = (150150, 11066770, 9116900, 882876280) := by decide +kernel
private theorem plateStats_105_51 : tailPlate 105 51 = (2860, 199654) := by decide +kernel
theorem groupStats_276_105_51 : statsWU 276 105 51 = (642070, 104777530, 43457388, 19947481840) :=
  statsWU_of_cached (by decide) baseStats_105_51 plateStats_105_51 (by decide +kernel)
theorem groupStats_277_105_51 : statsWU 277 105 51 = (644930, 105569750, 43657042, 20166926780) :=
  statsWU_of_cached (by decide) baseStats_105_51 plateStats_105_51 (by decide +kernel)

def baseRank_106_54 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2915 5882 8900) (quad 14829 20859 26988 36021)) (n (quad 45201 54525 66743 79151) (quad 91745 107220 122925 138855))) (n (n (quad 157650 176712 196035 218204) (quad 240674 263438 289026 314946)) (n (quad 341190 370233 399636 429390) (quad 461915 494825 528110 564135)))) (n (n (n (quad 600567 637395 676929 716889) (quad 757263 800306 843791 887705)) (n (quad 934248 981246 1028685 1078710) (quad 1129200 1180140 1233620 1287572))) (n (n (quad 1341980 1398879 1456254 1514088) (quad 1574361 1635111 1696320 1759914)) (n (quad 1823985 1888515 1955376 2022714) (quad 2090511 2160585 2231136 2302146))))) (n (n (n (n (quad 2375379 2449089 2523258 2599596) (quad 2676411 2753685 2833074 2912940)) (n (quad 2993265 3075651 3158514 3241836) (quad 3327165 3412971 3499236 3587454))) (n (n (quad 3676149 3765303 3856356 3947886) (quad 4039875 4133709 4228020 4322790)) (n (quad 4419351 4516389 4613886 4713120) (quad 4812831 4913001 5014854 5117184)))) (n (n (n (quad 5219973 5324391 5429286 5534640) (quad 5641569 5748975 5856840 5966226)) (n (quad 6076089 6186411 6298200 6410466) (quad 6523191 6637329 6751944 6867018))) (n (n (quad 6983451 7100361 7217730 7336404) (quad 7455555 7575165 7696026 7817364)) (n (quad 7939161 8062155 8185626 8309556) (quad 8434629 8560179 8686188 8813286)))))) (n (n (n (n (n (quad 8940861 9068895 9197964 9327510) (quad 9457515 9588501 9719964 9851886)) (n (quad 9984735 10118061 10251846 10386504) (quad 10521639 10657233 10793646 10930536))) (n (n (quad 11067885 11205999 11344590 11483640) (quad 11623401 11763639 11904336 12045690)) (n (quad 12187521 12329811 12472704 12616074) (quad 12759903 12904281 13049136 13194450)))) (n (n (n (quad 13340259 13486545 13633290 13780477) (quad 13928089 14076109 14224521 14373309)) (n (quad 14522457 14671950 14821773 14971911) (quad 15122350 15273076 15424075 15575334))) (n (n (quad 15726840 15878580 16030542 16182714) (quad 16335084 16487641 16640374 16793272)) (n (quad 16946325 17099523 17252856 17406315) (quad 17559891 17713575 17867359 18021235))))) (n (n (n (n (quad 18175195 18329232 18483339 18637509) (quad 18791736 18946014 19100337 19254700)) (n (quad 19409098 19563526 19717980 19872456) (quad 20026950 20181459 20335980 20490510))) (n (n (quad 20645047 20799589 20954134 21108681) (quad 21263229 21417777 21572325 21726873)) (n (quad 21881421 22035969 22190517 22345065) (quad 22499613 22654161 22808709 22963257)))) (quadraticTree 5 23117805 154548 0)))) (quadraticTree 8 28063341 154548 0)) (quadraticTree 9 67627629 154548 0))
def tailRank_106_54 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151524)) (n (quad 162351 173745 185724 198306) (quad 211509 225351 239850 255024))))) (n (n (n (n (quad 270891 287469 304776 322830) (quad 341649 361251 381654 402876)) (n (quad 424935 447849 471636 496314) (quad 521901 548415 575874 604296))) (n (n (quad 633699 664101 695520 727974) (quad 761481 796059 831726 868500)) (n (quad 906399 945441 985644 1027026) (quad 1069605 1113399 1158426 1204704)))) (n (n (n (quad 1252251 1301085 1351224 1402686) (quad 1455489 1509651 1565190 1622124)) (n (quad 1680471 1740249 1801476 1864170) (quad 1928349 1994031 2061234 2129976))) (n (n (quad 2200275 2272149 2345616 2420694) (quad 2497401 2575755 2655774 2737476)) (n (quad 2820879 2906001 2992860 3081474) (quad 3171861 3264039 3358026 3453840)))))) (n (n (n (n (n (quad 3551499 3651021 3752424 3855726) (quad 3960945 4068099 4177206 4288284)) (n (quad 4401351 4516425 4633524 4752666) (quad 4873869 4997151 5122530 5250024))) (n (n (quad 5379651 5511429 5645376 5781510) (quad 5919849 6060411 6203214 6348276)) (n (quad 6495615 6645249 6797196 6951474) (quad 7108101 7267095 7428474 7592256)))) (n (n (n (quad 7758459 7927101 8098200 8271773) (quad 8447837 8626409 8807505 8991141)) (n (quad 9177333 9366096 9557445 9751395) (quad 9947960 10147154 10348991 10553484))) (n (n (quad 10760646 10970490 11183028 11398272) (quad 11616234 11836925 12060356 12286538)) (n (quad 12515481 12747195 12981690 13218975) (quad 13459059 13701951 13947659 14196191))))) (n (n (n (n (quad 14447555 14701758 14958807 15218709) (quad 15481470 15747096 16015593 16286966)) (n (quad 16561220 16838360 17118390 17401314) (quad 17687136 17975859 18267486 18562020))) (n (n (quad 18859463 19159817 19463084 19769265) (quad 20078361 20390373 20705301 21023145)) (n (quad 21343905 21667581 21994173 22323681) (quad 22656105 22991445 23329701 23670873)))) (quadraticTree 5 24014961 347004 2916)))) (quadraticTree 8 36565425 440316 2916)) (quadraticTree 9 244464561 1186812 2916))
theorem rank_eq_106_54 : buildWUTables 106 54 = (baseRank_106_54, tailRank_106_54) := by
  decide +kernel
private theorem baseStats_106_54 : tailBase 106 54 = (154548, 11500947, 9479421, 926322075) := by decide +kernel
private theorem plateStats_106_54 : tailPlate 106 54 = (2916, 205587) := by decide +kernel
theorem groupStats_291_106_54 : statsWU 291 106 54 = (696924, 119162583, 47718603, 23860781631) :=
  statsWU_of_cached (by decide) baseStats_106_54 plateStats_106_54 (by decide +kernel)
theorem groupStats_292_106_54 : statsWU 292 106 54 = (699840, 120014055, 47924190, 24109411455) :=
  statsWU_of_cached (by decide) baseStats_106_54 plateStats_106_54 (by decide +kernel)

def baseRank_144_70 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 5324 10717 16182) (quad 26964 37884 48943 65311)) (n (quad 81882 98657 120730 143068) (quad 165672 193560 221772 250309))) (n (n (quad 284113 318297 352862 392674) (quad 432919 473598 519501 565887)) (n (quad 612757 664825 717423 770552) (quad 828850 887722 947169 1011753)))) (n (n (n (quad 1076952 1142767 1213684 1285254) (quad 1357478 1434766 1512742 1591407)) (n (quad 1675095 1759503 1844632 1934740) (quad 2025597 2117204 2213743 2311057))) (n (n (quad 2409147 2512119 2615889 2720458) (quad 2829856 2940072 3051107 3166915)) (n (quad 3283558 3401037 3523230 3646272) (quad 3770164 3898708 4028112 4158377))))) (n (n (n (n (quad 4293229 4428949 4565538 4706646) (quad 4848627 4991482 5138785 5286963)) (n (quad 5436018 5589448 5743755 5898940) (quad 6058428 6218792 6380037 6545509))) (n (n (quad 6711859 6879089 7050474 7222735) (quad 7395879 7573102 7751203 7930186)) (n (quad 8113176 8297042 8481793 8670475) (quad 8860035 9050479 9244782 9439961)))) (n (n (n (quad 9636027 9835876 10036603 10238216) (quad 10443540 10649740 10856829 11067553)) (n (quad 11279155 11491645 11707698 11924627) (quad 12142447 12363754 12585939 12809014))) (n (n (quad 13035504 13262870 13491129 13722727) (quad 13955203 14188571 14425206 14662717)) (n (quad 14901123 15142720 15385195 15628564) (quad 15875052 16122416 16370677 16621981)))))) (n (n (n (n (n (quad 16874163 17127241 17383290 17640215) (quad 17898039 18158758 18420355 18682850)) (n (quad 18948168 19214362 19481457 19751299) (quad 20022019 20293639 20567934 20843105))) (n (n (quad 21119179 21397852 21677403 21957856) (quad 22240836 22524692 22809453 23096665)) (n (quad 23384755 23673749 23965122 24257371) (quad 24550527 24845986 25142323 25439566)))) (n (n (n (quad 25739040 26039390 26340649 26644063) (quad 26948355 27253555 27560838 27868997)) (n (quad 28178067 28489144 28801099 29113964) (quad 29428764 29744440 30061029 30379477))) (n (n (quad 30698803 31019041 31341066 31663967) (quad 31987783 32313310 32639715 32967034)) (n (quad 33295992 33625826 33956577 34288891) (quad 34622083 34956191 35291790 35628265))))) (n (n (n (n (quad 35965659 36304468 36644155 36984760) (quad 37326708 37669532 38013277 38358289)) (n (quad 38704179 39050989 39398994 39747875) (quad 40097679 40448602 40800403 41153126))) (n (n (quad 41506896 41861542 42217113 42573655) (quad 42931075 43289419 43648662 44008782)) (n (quad 44369754 44731625 45094301 45457829) (quad 45822185 46187346 46553289 46919991)))) (n (n (n (quad 47287430 47655584 48024431 48393950) (quad 48764120 49134920 49506330 49878330)) (n (quad 50250900 50624021 50997674 51371840) (quad 51746501 52121639 52497236 52873275))) (n (n (quad 53249739 53626611 54003875 54381515) (quad 54759515 55137860 55516535 55895525)) (n (quad 56274816 56654394 57034245 57414356) (quad 57794714 58175306 58556120 58937144))))))) (n (n (n (n (n (n (quad 59318366 59699775 60081360 60463110) (quad 60845015 61227065 61609250 61991561)) (n (quad 62373989 62756525 63139161 63521889) (quad 63904701 64287590 64670549 65053571))) (n (n (quad 65436650 65819780 66202955 66586170) (quad 66969420 67352700 67736006 68119334)) (n (quad 68502680 68886041 69269414 69652796) (quad 70036185 70419579 70802976 71186375)))) (quadraticTree 5 71569775 383400 0)) (quadraticTree 6 83838575 383400 0)) (quadraticTree 7 108376175 383400 0))) (quadraticTree 9 157451375 383400 0))
def tailRank_144_70 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287914 305371 323610) (quad 342654 362526 383250 404850)) (n (quad 427349 450772 475142 500484) (quad 526821 554179 582580 612051))) (n (n (quad 642614 674295 707117 741106) (quad 776284 812678 850310 889206)) (n (quad 929389 970885 1013716 1057909) (quad 1103486 1150473 1198893 1248772)))) (n (n (n (quad 1300132 1353000 1407398 1463352) (quad 1520885 1580023 1640788 1703207)) (n (quad 1767302 1833099 1900621 1969894) (quad 2040940 2113786 2188454 2264970))) (n (n (quad 2343357 2423641 2505844 2589993) (quad 2676110 2764221 2854349 2946520)) (n (quad 3040756 3137084 3235526 3336108) (quad 3438853 3543787 3650932 3760315)))))) (n (n (n (n (n (quad 3871958 3985887 4102125 4220698) (quad 4341628 4464942 4590662 4718814)) (n (quad 4849421 4982509 5118100 5256221) (quad 5396894 5540145 5685997 5834476))) (n (n (quad 5985604 6139408 6295910 6455136) (quad 6617109 6781855 6949396 7119759)) (n (quad 7292966 7469043 7648013 7829902) (quad 8014732 8202530 8393318 8587122)))) (n (n (n (quad 8783965 8983873 9186868 9392977) (quad 9602222 9814629 10030221 10249024)) (n (quad 10471060 10696356 10924934 11156820) (quad 11392037 11630611 11872564 12117923))) (n (n (quad 12366710 12618951 12874669 13133890) (quad 13396636 13662934 13932806 14206278)) (n (quad 14483373 14764117 15048532 15336645) (quad 15628478 15924057 16223405 16526548))))) (n (n (n (n (quad 16833508 17144312 17458982 17777544) (quad 18100021 18426439 18756820 19091191)) (n (quad 19429574 19771995 20118477 20469046) (quad 20823724 21182538 21545510 21912666))) (n (n (quad 22284029 22659625 23039476 23423609) (quad 23812046 24204813 24601933 25003431)) (n (quad 25409330 25819655 26234429 26653676) (quad 27077420 27505684 27938491 28375864)))) (n (n (n (quad 28817825 29264396 29715599 30171455) (quad 30631985 31097210 31567150 32041825)) (n (quad 32521255 33005459 33494456 33988265) (quad 34486904 34990391 35498744 36011980))) (n (n (quad 36530116 37053169 37581155 38114090) (quad 38651990 39194870 39742745 40295630)) (n (quad 40853539 41416486 41984485 42557549) (quad 43135691 43718924 44307260 44900711))))))) (n (n (n (n (n (n (quad 45499289 46103005 46711870 47325895) (quad 47945090 48569465 49199030 49833794)) (n (quad 50473766 51118955 51769369 52425016) (quad 53085904 53752040 54423431 55100084))) (n (n (quad 55782005 56469200 57161675 57859435) (quad 58562485 59270830 59984474 60703421)) (n (quad 61427675 62157239 62892116 63632309) (quad 64377820 65128651 65884804 66646280)))) (quadraticTree 5 67413080 772125 5325)) (quadraticTree 6 94762280 942525 5325)) (quadraticTree 7 165819080 1283325 5325))) (quadraticTree 9 373366280 1964925 5325))
theorem rank_eq_144_70 : buildWUTables 144 70 = (baseRank_144_70, tailRank_144_70) := by
  decide +kernel
private theorem baseStats_144_70 : tailBase 144 70 = (383400, 38849425, 31997570, 4257914375) := by decide +kernel
private theorem plateStats_144_70 : tailPlate 144 70 = (5325, 510135) := by decide +kernel
theorem groupStats_466_144_70 : statsWU 466 144 70 = (2103375, 563441800, 196771175, 179212051400) :=
  statsWU_of_cached (by decide) baseStats_144_70 plateStats_144_70 (by decide +kernel)
theorem groupStats_480_144_70 : statsWU 480 144 70 = (2177925, 598741225, 203913065, 195927540575) :=
  statsWU_of_cached (by decide) baseStats_144_70 plateStats_144_70 (by decide +kernel)

end Koala7000.Anchor25QCert
