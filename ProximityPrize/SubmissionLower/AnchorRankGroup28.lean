import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_47_22 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 597 1215 1856) (quad 3088 4361 5676 7574)) (n (quad 9530 11544 14130 16788) (quad 19517 22804 26174 29625))) (n (n (quad 33617 37700 41871 46563) (quad 51351 56231 61609 67085)) (n (quad 72655 78698 84841 91078) (quad 97764 104549 111430 118733)))) (n (n (n (quad 126137 133636 141533 149530) (quad 157624 166089 174656 183319)) (n (quad 192329 201440 210649 220178) (quad 229810 239539 249564 259691))) (n (n (quad 269917 280412 291011 301708) (quad 312650 323695 334840 346203)) (n (quad 357671 369238 380999 392864) (quad 404830 416963 429202 441541))))) (n (n (n (n (quad 454023 466610 479299 492104) (quad 505016 518029 531134 544346)) (n (quad 557635 571016 584481 598023) (quad 611635 625310 639042 652825))) (n (n (quad 666653 680521 694424 708357) (quad 722316 736297 750296 764310)) (n (quad 778336 792371 806413 820460) (quad 834510 848562 862615 876668)))) (quadraticTree 5 890721 14053 0))) (quadraticTree 7 1340417 14053 0)) (quadraticTree 8 3139201 14053 0)) (quadraticTree 9 6736769 14053 0))
def tailRank_47_22 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6785 7872 9082 10424) (quad 11905 13535 15320 17270)))) (n (n (n (quad 19392 21695 24186 26875) (quad 29768 32875 36203 39761)) (n (quad 43556 47598 51893 56451) (quad 61279 66386 71779 77468))) (n (n (quad 83459 89762 96384 103334) (quad 110619 118249 126230 134572)) (n (quad 143282 152369 161840 171705) (quad 181970 192645 203737 215255))))) (n (n (n (n (quad 227206 239600 252443 265745) (quad 279513 293756 308481 323697)) (n (quad 339411 355631 372365 389620) (quad 407403 425721 444580 463986))) (n (n (quad 483945 504462 525542 547190) (quad 569410 592206 615582 639541)) (n (quad 664086 689220 714945 741263) (quad 768176 795685 823791 852495)))) (quadraticTree 5 881797 29900 598))) (quadraticTree 7 2135205 49036 598)) (quadraticTree 8 13272357 125580 598)) (quadraticTree 9 64939557 278668 598))
theorem rank_eq_47_22 : buildWUTables 47 22 = (baseRank_47_22, tailRank_47_22) := by
  decide +kernel
private theorem baseStats_47_22 : tailBase 47 22 = (14053, 458367, 377315, 16236597) := by decide +kernel
private theorem plateStats_47_22 : tailPlate 47 22 = (598, 18607) := by decide +kernel
theorem groupStats_173_47_22 : statsWU 173 47 22 = (89999, 8812427, 2740404, 1037254621) :=
  statsWU_of_cached (by decide) baseStats_47_22 plateStats_47_22 (by decide +kernel)
theorem groupStats_185_47_22 : statsWU 185 47 22 = (97175, 10100519, 2963688, 1268552649) :=
  statsWU_of_cached (by decide) baseStats_47_22 plateStats_47_22 (by decide +kernel)
theorem groupStats_186_47_22 : statsWU 186 47 22 = (97773, 10211747, 2982295, 1289241057) :=
  statsWU_of_cached (by decide) baseStats_47_22 plateStats_47_22 (by decide +kernel)
theorem groupStats_187_47_22 : statsWU 187 47 22 = (98371, 10323573, 3000902, 1310152519) :=
  statsWU_of_cached (by decide) baseStats_47_22 plateStats_47_22 (by decide +kernel)
theorem groupStats_188_47_22 : statsWU 188 47 22 = (98969, 10435997, 3019509, 1331288231) :=
  statsWU_of_cached (by decide) baseStats_47_22 plateStats_47_22 (by decide +kernel)
theorem groupStats_189_47_22 : statsWU 189 47 22 = (99567, 10549019, 3038116, 1352649389) :=
  statsWU_of_cached (by decide) baseStats_47_22 plateStats_47_22 (by decide +kernel)
theorem groupStats_190_47_22 : statsWU 190 47 22 = (100165, 10662639, 3056723, 1374237189) :=
  statsWU_of_cached (by decide) baseStats_47_22 plateStats_47_22 (by decide +kernel)

def baseRank_48_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 624 1271 1940) (quad 3229 4561 5934 7920)) (n (quad 9966 12069 14775 17555) (quad 20405 23845 27370 30975))) (n (n (quad 35154 39426 43785 48699) (quad 53711 58814 64450 70186)) (n (quad 76014 82350 88786 95314) (quad 102325 109436 116639 124300)))) (n (n (n (quad 132061 139914 148200 156586) (quad 165064 173950 182936 192014)) (n (quad 201475 211036 220689 230700) (quad 240811 251014 261550 272186))) (n (n (quad 282914 293950 305086 316314) (quad 327825 339436 351139 363100)) (n (quad 375161 387314 399700 412186) (quad 424764 437550 450436 463414))))) (n (n (n (n (quad 476575 489836 503189 516700) (quad 530311 544014 557850 571786)) (n (quad 585814 599950 614186 628514) (quad 642926 657415 671974 686596))) (n (n (quad 701275 716005 730780 745595) (quad 760445 775325 790231 805159)) (n (quad 820105 835066 850039 865021) (quad 880010 895004 910001 925000)))) (quadraticTree 5 940000 15000 0))) (quadraticTree 7 1420000 15000 0)) (quadraticTree 8 3340000 15000 0)) (quadraticTree 9 7180000 15000 0))
def tailRank_48_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9089 10436) (quad 11925 13564 15361 17325)))) (n (n (n (quad 19464 21786 24300 27014) (quad 29936 33075 36439 40036)) (n (quad 43875 47964 52311 56925) (quad 61814 66986 72450 78214))) (n (n (quad 84286 90675 97389 104436) (quad 111825 119564 127661 136125)) (n (quad 144964 154186 163800 173814) (quad 184236 195075 206339 218036))))) (n (n (n (n (quad 230175 242764 255811 269325) (quad 283314 297786 312750 328214)) (n (quad 344186 360675 377689 395236) (quad 413324 431960 451151 470904))) (n (n (quad 491225 512120 533595 555655) (quad 578305 601550 625394 649841)) (n (quad 674895 700559 726836 753729) (quad 781240 809371 838124 867500)))) (quadraticTree 5 897500 30625 625))) (quadraticTree 7 2187500 50625 625)) (quadraticTree 8 13747500 130625 625)) (quadraticTree 9 67587500 290625 625))
theorem rank_eq_48_25 : buildWUTables 48 25 = (baseRank_48_25, tailRank_48_25) := by
  decide +kernel
private theorem baseStats_48_25 : tailBase 48 25 = (15000, 500000, 412600, 18095000) := by decide +kernel
private theorem plateStats_48_25 : tailPlate 48 25 = (625, 19900) := by decide +kernel
theorem groupStats_183_48_25 : statsWU 183 48 25 = (100000, 10317500, 3119000, 1283022500) :=
  statsWU_of_cached (by decide) baseStats_48_25 plateStats_48_25 (by decide +kernel)
theorem groupStats_184_48_25 : statsWU 184 48 25 = (100625, 10432500, 3138900, 1304182500) :=
  statsWU_of_cached (by decide) baseStats_48_25 plateStats_48_25 (by decide +kernel)
theorem groupStats_185_48_25 : statsWU 185 48 25 = (101250, 10548125, 3158800, 1325573125) :=
  statsWU_of_cached (by decide) baseStats_48_25 plateStats_48_25 (by decide +kernel)

def baseRank_49_28 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 649 1321 2016) (quad 3356 4739 6165 8229)) (n (quad 10353 12537 15349 18235) (quad 21195 24770 28430 32175))) (n (n (quad 36519 40956 45486 50596) (quad 55804 61110 66974 72938)) (n (quad 79002 85599 92296 99093) (quad 106398 113802 121307 129294)))) (n (n (n (quad 137380 145567 154211 162953) (quad 171797 181072 190445 199920)) (n (quad 209801 219779 229860 240321) (quad 250879 261540 272556 283668))) (n (n (quad 294884 306429 318070 329815) (quad 341864 354008 366257 378784)) (n (quad 391406 404133 417113 430187) (quad 443367 456774 470275 483882))))) (n (n (n (n (quad 497691 511593 525602 539787) (quad 554065 568450 582986 597614)) (n (quad 612350 627211 642164 657225) (quad 672386 687639 702976 718390))) (n (n (quad 733874 749421 765025 780680) (quad 796380 812120 827895 843700)) (n (quad 859531 875384 891255 907141) (quad 923039 938946 954860 970779)))) (n (n (n (quad 986701 1002625 1018550 1034475) (quad 1050400 1066325 1082250 1098175)) (n (quad 1114100 1130025 1145950 1161875) (quad 1177800 1193725 1209650 1225575))) (quadraticTree 4 1241500 15925 0)))) (quadraticTree 7 1496300 15925 0)) (quadraticTree 8 3534700 15925 0)) (quadraticTree 9 7611500 15925 0))
def tailRank_49_28 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9089 10437) (quad 11927 13568 15368 17336)))) (n (n (n (quad 19480 21809 24331 27055) (quad 29989 33142 36522 40138)) (n (quad 43998 48111 52485 57129) (quad 62051 67260 72764 78572))) (n (n (quad 84692 91133 97903 105011) (quad 112465 120274 128446 136990)) (n (quad 145914 155227 164937 175053) (quad 185583 196536 207920 219744))))) (n (n (n (n (quad 232016 244745 257939 271607) (quad 285757 300398 315538 331186)) (n (quad 347350 364039 381261 399025) (quad 417339 436211 455649 475660))) (n (n (quad 496251 517429 539200 561570) (quad 584545 608130 632330 657150)) (n (quad 682594 708666 735370 762709) (quad 790686 819304 848565 878471)))) (n (n (n (quad 909024 940225 972075 1004575) (quad 1037725 1071525 1105975 1141075)) (n (quad 1176825 1213225 1250275 1287975) (quad 1326325 1365325 1404975 1445275))) (quadraticTree 4 1486225 41600 650)))) (quadraticTree 7 2229825 52000 650)) (quadraticTree 8 14169025 135200 650)) (quadraticTree 9 69996225 301600 650))
theorem rank_eq_49_28 : buildWUTables 49 28 = (baseRank_49_28, tailRank_49_28) := by
  decide +kernel
private theorem baseStats_49_28 : tailBase 49 28 = (15925, 542100, 447200, 20033000) := by decide +kernel
private theorem plateStats_49_28 : tailPlate 49 28 = (650, 21125) := by decide +kernel
theorem groupStats_187_49_28 : statsWU 187 49 28 = (106275, 11203400, 3383575, 1423529900) :=
  statsWU_of_cached (by decide) baseStats_49_28 plateStats_49_28 (by decide +kernel)
theorem groupStats_188_49_28 : statsWU 188 49 28 = (106925, 11325600, 3404700, 1446503500) :=
  statsWU_of_cached (by decide) baseStats_49_28 plateStats_49_28 (by decide +kernel)
theorem groupStats_189_49_28 : statsWU 189 49 28 = (107575, 11448450, 3425825, 1469722150) :=
  statsWU_of_cached (by decide) baseStats_49_28 plateStats_49_28 (by decide +kernel)
theorem groupStats_190_49_28 : statsWU 190 49 28 = (108225, 11571950, 3446950, 1493187150) :=
  statsWU_of_cached (by decide) baseStats_49_28 plateStats_49_28 (by decide +kernel)

def baseRank_66_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1146 2321 3530) (quad 5876 8282 10749 14345)) (n (quad 18026 21795 26680 31674) (quad 36779 42985 49321 55788))) (n (n (quad 63338 71036 78882 87790) (quad 96861 106094 116365 126811)) (n (quad 137430 149060 160874 172869) (quad 185845 199011 212363 226663)))) (n (n (n (quad 241157 255840 271438 287232) (quad 303219 320085 337151 354410)) (n (quad 372515 390819 409320 428628) (quad 448139 467845 488325 509006))) (n (n (quad 529886 551501 573321 595338) (quad 618057 640979 664102 687888)) (n (quad 711881 736073 760895 785922) (quad 811152 836973 863003 889234))))) (n (n (n (n (quad 916023 943019 970220 997940) (quad 1025871 1054005 1082625 1111454)) (n (quad 1140490 1169973 1199669 1229570) (quad 1259885 1290411 1321146 1352256))) (n (n (quad 1383581 1415113 1446987 1479074) (quad 1511372 1543973 1576791 1609818)) (n (quad 1643115 1676627 1710352 1744308) (quad 1778483 1812869 1847453 1882255)))) (n (n (n (quad 1917235 1952412 1987775 2023315) (quad 2059020 2094911 2130947 2167148)) (n (quad 2203504 2240005 2276641 2313403) (quad 2350282 2387269 2424356 2461535))) (n (n (quad 2498798 2536138 2573548 2611021) (quad 2648551 2686132 2723758 2761424)) (n (quad 2799125 2836856 2874613 2912392) (quad 2950189 2988001 3025825 3063658)))))) (n (n (n (n (n (quad 3101498 3139343 3177191 3215041) (quad 3252892 3290743 3328594 3366445)) (n (quad 3404296 3442147 3479998 3517849) (quad 3555700 3593551 3631402 3669253))) (quadraticTree 4 3707104 37851 0)) (quadraticTree 5 4312720 37851 0)) (quadraticTree 6 5523952 37851 0))) (quadraticTree 8 7946416 37851 0)) (quadraticTree 9 17636272 37851 0))
def tailRank_66_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19568 21942 24523 27323) (quad 30351 33620 37139 40921)) (n (quad 44975 49315 53949 58892) (quad 64152 69743 75674 81959))) (n (n (quad 88606 95630 103039 110847) (quad 119063 127701 136769 146282)) (n (quad 156248 166681 177590 188989) (quad 200886 213296 226227 239693))))) (n (n (n (n (quad 253703 268271 283405 299120) (quad 315424 332331 349850 367995)) (n (quad 386774 406202 426287 447043) (quad 468479 490609 513441 536990))) (n (n (quad 561264 586277 612038 638561) (quad 665854 693932 722803 752481)) (n (quad 782975 814299 846461 879476) (quad 913352 948103 983738 1020270)))) (n (n (n (quad 1057708 1096065 1135350 1175575) (quad 1216750 1258886 1301993 1346082)) (n (quad 1391163 1437246 1484341 1532457) (quad 1581603 1631788 1683020 1735307))) (n (n (quad 1788657 1843077 1898574 1955155) (quad 2012826 2071593 2131462 2192438)) (n (quad 2254526 2317731 2382057 2447508) (quad 2514088 2581800 2650647 2720632)))))) (n (n (n (n (n (quad 2791757 2864024 2937435 3011991) (quad 3087693 3164542 3242538 3321681)) (n (quad 3401971 3483408 3565992 3649723) (quad 3734601 3820626 3907798 3996117))) (quadraticTree 4 4085583 90613 1147)) (quadraticTree 5 5673031 108965 1147)) (quadraticTree 6 9728823 145669 1147))) (quadraticTree 8 21363991 219077 1147)) (quadraticTree 9 114885783 512709 1147))
theorem rank_eq_66_30 : buildWUTables 66 30 = (baseRank_66_30, tailRank_66_30) := by
  decide +kernel
private theorem baseStats_66_30 : tailBase 66 30 = (37851, 1743440, 1430650, 87080240) := by decide +kernel
private theorem plateStats_66_30 : tailPlate 66 30 = (1147, 50096) := by decide +kernel
theorem groupStats_141_66_30 : statsWU 141 66 30 = (125023, 10765742, 5237946, 1062840022) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_142_66_30 : statsWU 142 66 30 = (126170, 10928616, 5288042, 1085968130) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_143_66_30 : statsWU 143 66 30 = (127317, 11092637, 5338138, 1109423133) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_144_66_30 : statsWU 144 66 30 = (128464, 11257805, 5388234, 1133207325) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_145_66_30 : statsWU 145 66 30 = (129611, 11424120, 5438330, 1157323000) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_146_66_30 : statsWU 146 66 30 = (130758, 11591582, 5488426, 1181772452) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_147_66_30 : statsWU 147 66 30 = (131905, 11760191, 5538522, 1206557975) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_148_66_30 : statsWU 148 66 30 = (133052, 11929947, 5588618, 1231681863) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_149_66_30 : statsWU 149 66 30 = (134199, 12100850, 5638714, 1257146410) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_150_66_30 : statsWU 150 66 30 = (135346, 12272900, 5688810, 1282953910) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_151_66_30 : statsWU 151 66 30 = (136493, 12446097, 5738906, 1309106657) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_152_66_30 : statsWU 152 66 30 = (137640, 12620441, 5789002, 1335606945) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_153_66_30 : statsWU 153 66 30 = (138787, 12795932, 5839098, 1362457068) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_154_66_30 : statsWU 154 66 30 = (139934, 12972570, 5889194, 1389659320) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_155_66_30 : statsWU 155 66 30 = (141081, 13150355, 5939290, 1417215995) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_156_66_30 : statsWU 156 66 30 = (142228, 13329287, 5989386, 1445129387) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_157_66_30 : statsWU 157 66 30 = (143375, 13509366, 6039482, 1473401790) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_158_66_30 : statsWU 158 66 30 = (144522, 13690592, 6089578, 1502035498) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_159_66_30 : statsWU 159 66 30 = (145669, 13872965, 6139674, 1531032805) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_160_66_30 : statsWU 160 66 30 = (146816, 14056485, 6189770, 1560396005) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_161_66_30 : statsWU 161 66 30 = (147963, 14241152, 6239866, 1590127392) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_162_66_30 : statsWU 162 66 30 = (149110, 14426966, 6289962, 1620229260) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_163_66_30 : statsWU 163 66 30 = (150257, 14613927, 6340058, 1650703903) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_167_66_30 : statsWU 167 66 30 = (154845, 15373241, 6540442, 1776376105) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_168_66_30 : statsWU 168 66 30 = (155992, 15565937, 6590538, 1808749033) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_169_66_30 : statsWU 169 66 30 = (157139, 15759780, 6640634, 1841508500) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_170_66_30 : statsWU 170 66 30 = (158286, 15954770, 6690730, 1874656800) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_171_66_30 : statsWU 171 66 30 = (159433, 16150907, 6740826, 1908196227) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_172_66_30 : statsWU 172 66 30 = (160580, 16348191, 6790922, 1942129075) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_173_66_30 : statsWU 173 66 30 = (161727, 16546622, 6841018, 1976457638) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_174_66_30 : statsWU 174 66 30 = (162874, 16746200, 6891114, 2011184210) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_175_66_30 : statsWU 175 66 30 = (164021, 16946925, 6941210, 2046311085) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_176_66_30 : statsWU 176 66 30 = (165168, 17148797, 6991306, 2081840557) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_177_66_30 : statsWU 177 66 30 = (166315, 17351816, 7041402, 2117774920) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_178_66_30 : statsWU 178 66 30 = (167462, 17555982, 7091498, 2154116468) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_180_66_30 : statsWU 180 66 30 = (169756, 17967755, 7191690, 2228030295) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_181_66_30 : statsWU 181 66 30 = (170903, 18175362, 7241786, 2265607162) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_183_66_30 : statsWU 183 66 30 = (173197, 18594017, 7341978, 2342012273) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_184_66_30 : statsWU 184 66 30 = (174344, 18805065, 7392074, 2380845105) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_191_66_30 : statsWU 191 66 30 = (182373, 20314517, 7742746, 2664654197) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_238_66_30 : statsWU 238 66 30 = (236282, 31904952, 10097258, 5166516978) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_239_66_30 : statsWU 239 66 30 = (237429, 32179085, 10147354, 5232034765) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_254_66_30 : statsWU 254 66 30 = (254634, 36428720, 10898794, 6282015770) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_255_66_30 : statsWU 255 66 30 = (255781, 36721205, 10948890, 6356599445) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_256_66_30 : statsWU 256 66 30 = (256928, 37014837, 10998986, 6431769237) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_257_66_30 : statsWU 257 66 30 = (258075, 37309616, 11049082, 6507527440) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_258_66_30 : statsWU 258 66 30 = (259222, 37605542, 11099178, 6583876348) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_259_66_30 : statsWU 259 66 30 = (260369, 37902615, 11149274, 6660818255) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_260_66_30 : statsWU 260 66 30 = (261516, 38200835, 11199370, 6738355455) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_261_66_30 : statsWU 261 66 30 = (262663, 38500202, 11249466, 6816490242) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_262_66_30 : statsWU 262 66 30 = (263810, 38800716, 11299562, 6895224910) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_263_66_30 : statsWU 263 66 30 = (264957, 39102377, 11349658, 6974561753) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_264_66_30 : statsWU 264 66 30 = (266104, 39405185, 11399754, 7054503065) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_265_66_30 : statsWU 265 66 30 = (267251, 39709140, 11449850, 7135051140) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_266_66_30 : statsWU 266 66 30 = (268398, 40014242, 11499946, 7216208272) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_267_66_30 : statsWU 267 66 30 = (269545, 40320491, 11550042, 7297976755) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)

def baseRank_67_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1189 2410 3663) (quad 6101 8600 11160 14898)) (n (quad 18723 22635 27715 32905) (quad 38205 44660 51245 57960))) (n (n (quad 65814 73815 81963 91231) (quad 100660 110250 120938 131798)) (n (quad 142830 154935 167220 179685) (quad 193195 206890 220770 235664)))) (n (n (n (quad 250745 266013 282261 298696) (quad 315318 332886 350640 368582)) (n (quad 387435 406474 425701 445805) (quad 466094 486572 507892 529397))) (n (n (quad 551091 573593 596279 619155) (quad 642804 666637 690660 715422)) (n (quad 740367 765503 791343 817366) (quad 843580 870464 897530 924788))))) (n (n (n (n (quad 952681 980756 1009023 1037891) (quad 1066940 1096182 1125990 1155979)) (n (quad 1186161 1216875 1247769 1278857) (quad 1310442 1342207 1374166 1406588))) (n (n (quad 1439189 1471985 1505209 1538612) (quad 1572210 1606202 1640372 1674738)) (n (quad 1709463 1744366 1779465 1814889) (quad 1850490 1886288 1922376 1958641)))) (n (n (n (quad 1995103 2031821 2068715 2105807) (quad 2143120 2180609 2218296 2256170)) (n (quad 2294220 2332435 2370805 2409320) (quad 2447970 2486746 2525639 2564640))) (n (n (quad 2603741 2642934 2682211 2721565) (quad 2760989 2800476 2840020 2879615)) (n (quad 2919255 2958935 2998650 3038395) (quad 3078166 3117959 3157770 3197596)))))) (n (n (n (n (n (quad 3237434 3277281 3317135 3356994) (quad 3396856 3436720 3476585 3516450)) (n (quad 3556315 3596180 3636045 3675910) (quad 3715775 3755640 3795505 3835370))) (quadraticTree 4 3875235 39865 0)) (quadraticTree 5 4513075 39865 0)) (quadraticTree 6 5788755 39865 0))) (quadraticTree 8 8340115 39865 0)) (quadraticTree 9 18545555 39865 0))
def tailRank_67_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27338) (quad 30378 33662 37202 41009)) (n (quad 45095 49471 54149 59140) (quad 64456 70108 76108 82467))) (n (n (quad 89197 96309 103815 111726) (quad 120054 128810 138006 147653)) (n (quad 157763 168347 179417 190984) (quad 203060 215656 228784 242455))))) (n (n (n (n (quad 256681 271473 286843 302802) (quad 319362 336534 354330 372761)) (n (quad 391839 411575 431981 453068) (quad 474848 497332 520532 544459))) (n (n (quad 569125 594541 620719 647670) (quad 675406 703938 733278 763437)) (n (quad 794427 826259 858945 892496) (quad 926924 962240 998456 1035583)))) (n (n (n (quad 1073633 1112617 1152547 1193434) (quad 1235290 1278126 1321954 1366785)) (n (quad 1412630 1459500 1507405 1556355) (quad 1606360 1657429 1709571 1762795))) (n (n (quad 1817109 1872521 1929039 1986670) (quad 2045421 2105299 2166310 2228460)) (n (quad 2291755 2356200 2421800 2488560) (quad 2556484 2625576 2695840 2767279)))))) (n (n (n (n (n (quad 2839896 2913694 2988675 3064841) (quad 3142194 3220735 3300465 3381385)) (n (quad 3463495 3546795 3631285 3716965) (quad 3803835 3891895 3981145 4071585))) (quadraticTree 4 4163215 92820 1190)) (quadraticTree 5 5791135 111860 1190)) (quadraticTree 6 9960895 149940 1190))) (quadraticTree 8 21956095 226100 1190)) (quadraticTree 9 118679295 530740 1190))
theorem rank_eq_67_33 : buildWUTables 67 33 = (baseRank_67_33, tailRank_67_33) := by
  decide +kernel
private theorem baseStats_67_33 : tailBase 67 33 = (39865, 1865325, 1538075, 94607975) := by decide +kernel
private theorem plateStats_67_33 : tailPlate 67 33 = (1190, 52955) := by decide +kernel
theorem groupStats_247_67_33 : statsWU 247 67 33 = (255255, 35681555, 11122930, 5991770785) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_248_67_33 : statsWU 248 67 33 = (256445, 35976675, 11175885, 6064960545) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_249_67_33 : statsWU 249 67 33 = (257635, 36272985, 11228840, 6138741735) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_250_67_33 : statsWU 250 67 33 = (258825, 36570485, 11281795, 6213116735) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_251_67_33 : statsWU 251 67 33 = (260015, 36869175, 11334750, 6288087925) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_252_67_33 : statsWU 252 67 33 = (261205, 37169055, 11387705, 6363657685) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_253_67_33 : statsWU 253 67 33 = (262395, 37470125, 11440660, 6439828395) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_254_67_33 : statsWU 254 67 33 = (263585, 37772385, 11493615, 6516602435) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_255_67_33 : statsWU 255 67 33 = (264775, 38075835, 11546570, 6593982185) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_256_67_33 : statsWU 256 67 33 = (265965, 38380475, 11599525, 6671970025) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_257_67_33 : statsWU 257 67 33 = (267155, 38686305, 11652480, 6750568335) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_258_67_33 : statsWU 258 67 33 = (268345, 38993325, 11705435, 6829779495) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_259_67_33 : statsWU 259 67 33 = (269535, 39301535, 11758390, 6909605885) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_260_67_33 : statsWU 260 67 33 = (270725, 39610935, 11811345, 6990049885) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_261_67_33 : statsWU 261 67 33 = (271915, 39921525, 11864300, 7071113875) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_262_67_33 : statsWU 262 67 33 = (273105, 40233305, 11917255, 7152800235) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_263_67_33 : statsWU 263 67 33 = (274295, 40546275, 11970210, 7235111345) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)

def baseRank_68_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1224 2481 3770) (quad 6279 8851 11484 15330)) (n (quad 19266 23289 28515 33855) (quad 39305 45945 52720 59625))) (n (n (quad 67704 75936 84315 93849) (quad 103551 113414 124410 135586)) (n (quad 146934 159390 172035 184860) (quad 198765 212865 227150 242484)))) (n (n (n (quad 258016 273735 290469 307401) (quad 324520 342619 360916 379400)) (n (quad 398829 418456 438270 458994) (quad 479916 501025 523009 545191))) (n (n (quad 567560 590769 614176 637770) (quad 662169 686766 711550 737104)) (n (quad 762856 788795 815469 842341) (quad 869400 897159 925116 953260))))) (n (n (n (n (quad 982069 1011076 1040270 1070094) (quad 1100116 1130325 1161129 1192131)) (n (quad 1223320 1255069 1287016 1319150) (quad 1351809 1384666 1417710 1451244))) (n (n (quad 1484976 1518895 1553269 1587841) (quad 1622600 1657779 1693156 1728720)) (n (quad 1764669 1800816 1837150 1873834) (quad 1910716 1947785 1985169 2022751)))) (n (n (n (quad 2060520 2098569 2136816 2175250) (quad 2213929 2252806 2291870 2331144)) (n (quad 2370616 2410275 2450110 2490110) (quad 2530265 2570565 2611000 2651561))) (n (n (quad 2692239 2733025 2773911 2814889) (quad 2855951 2897090 2938299 2979571)) (n (quad 3020900 3062280 3103705 3145170) (quad 3186670 3228200 3269756 3311334)))))) (n (n (n (n (n (quad 3352930 3394541 3436164 3477796) (quad 3519435 3561079 3602726 3644375)) (n (quad 3686025 3727675 3769325 3810975) (quad 3852625 3894275 3935925 3977575))) (quadraticTree 4 4019225 41650 0)) (quadraticTree 5 4685625 41650 0)) (quadraticTree 6 6018425 41650 0))) (quadraticTree 8 8684025 41650 0)) (quadraticTree 9 19346425 41650 0))
def tailRank_68_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30380 33666 37209 41020)) (n (quad 45111 49494 54180 59181) (quad 64509 70175 76191 82569))) (n (n (quad 89320 96456 103989 111930) (quad 120291 129084 138320 148011)) (n (quad 158169 168805 179931 191559) (quad 203700 216366 229569 243320))))) (n (n (n (n (quad 257631 272514 287980 304041) (quad 320709 337995 355911 374469)) (n (quad 393680 413556 434109 455350) (quad 477291 499944 523320 547431))) (n (n (quad 572289 597905 624291 651459) (quad 679420 708186 737769 768180)) (n (quad 799431 831534 864500 898341) (quad 933069 968695 1005231 1042689)))) (n (n (n (quad 1081080 1120416 1160709 1201970) (quad 1244211 1287444 1331680 1376931)) (n (quad 1423209 1470525 1518890 1568315) (quad 1618810 1670385 1723050 1776814))) (n (n (quad 1831686 1887675 1944789 2003036) (quad 2062424 2122960 2184651 2247504)) (n (quad 2311525 2376720 2443095 2510655) (quad 2579405 2649350 2720494 2792841)))))) (n (n (n (n (n (quad 2866395 2941159 3017136 3094329) (quad 3172740 3252371 3333224 3415300)) (n (quad 3498600 3583125 3668875 3755850) (quad 3844050 3933475 4024125 4116000))) (quadraticTree 4 4209100 94325 1225)) (quadraticTree 5 5865300 113925 1225)) (quadraticTree 6 10118500 153125 1225))) (quadraticTree 8 22388100 231525 1225)) (quadraticTree 9 121642500 545125 1225))
theorem rank_eq_68_36 : buildWUTables 68 36 = (baseRank_68_36, tailRank_68_36) := by
  decide +kernel
private theorem baseStats_68_36 : tailBase 68 36 = (41650, 1978375, 1631490, 101855075) := by decide +kernel
private theorem plateStats_68_36 : tailPlate 68 36 = (1225, 55335) := by decide +kernel
theorem groupStats_256_68_36 : statsWU 256 68 36 = (273175, 39485425, 12089805, 6867169925) :=
  statsWU_of_cached (by decide) baseStats_68_36 plateStats_68_36 (by decide +kernel)

def baseRank_86_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1931 3902 5916) (quad 9854 13872 17971 23986)) (n (quad 30117 36365 44518 52820) (quad 61272 71615 82137 92839))) (n (n (quad 105415 118197 131186 146029) (quad 161102 176406 193541 210927)) (n (quad 228565 248008 267720 287702) (quad 309460 331502 353829 377900)))) (n (n (n (quad 402267 426931 453304 479982) (quad 506966 535621 564587 593865)) (n (quad 624773 655995 687532 720656) (quad 754095 787852 823151 858767))) (n (n (quad 894701 932134 969882 1007951) (quad 1047472 1087310 1127468 1169035)) (n (quad 1210917 1253122 1296689 1340573) (quad 1384779 1430304 1476144 1522309))))) (n (n (n (n (quad 1569746 1617500 1665578 1714885) (quad 1764507 1814456 1865587 1917035)) (n (quad 1968809 2021722 2074950 2128507) (quad 2183156 2238122 2293416 2349759))) (n (n (quad 2406417 2463406 2521397 2579705) (quad 2638343 2697940 2757852 2818097)) (n (quad 2879254 2940728 3002534 3065209) (quad 3128199 3191524 3255671 3320135)))) (n (n (n (quad 3384933 3450510 3516402 3582631) (quad 3649592 3716870 3784484 3852787)) (n (quad 3921405 3990362 4059961 4129877) (quad 4200131 4270984 4342152 4413661))) (n (n (quad 4485722 4558100 4630818 4704045) (quad 4777587 4851472 4925819 5000483)) (n (quad 5075489 5150914 5226654 5302739) (quad 5379196 5455970 5533088 5610535)))))) (n (n (n (n (n (quad 5688298 5766362 5844755 5923421) (quad 6002388 6081642 6161169 6240956)) (n (quad 6320990 6401258 6481748 6562448) (quad 6643346 6724431 6805692 6887118))) (n (n (quad 6968699 7050425 7132286 7214273) (quad 7296377 7378589 7460901 7543305)) (n (quad 7625793 7708358 7790993 7873691) (quad 7956446 8039252 8122103 8204994)))) (n (n (n (quad 8287920 8370876 8453858 8536862) (quad 8619884 8702921 8785970 8869028)) (n (quad 8952093 9035163 9118236 9201311) (quad 9284387 9367463 9450539 9533615))) (quadraticTree 4 9616691 83076 0))) (quadraticTree 6 10945907 83076 0))) (quadraticTree 8 16262771 83076 0)) (quadraticTree 9 37530227 83076 0))
def tailRank_86_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64737 70492 76620 83134))) (n (n (quad 90050 97381 105144 113351) (quad 122019 131161 140793 150928)) (n (quad 161583 172770 184506 196804) (quad 209680 223147 237222 251917))))) (n (n (n (n (quad 267249 283231 299879 317206) (quad 335229 353960 373416 393610)) (n (quad 414558 436273 458772 482067) (quad 506175 531109 556885 583516))) (n (n (quad 611019 639406 668694 698896) (quad 730028 762103 795138 829145)) (n (quad 864141 900139 937155 975202) (quad 1014297 1054452 1095684 1138006)))) (n (n (n (quad 1181434 1225981 1271664 1318495) (quad 1366491 1415665 1466033 1517608)) (n (quad 1570407 1624442 1679730 1736284) (quad 1794120 1853251 1913694 1975461))) (n (n (quad 2038569 2103031 2168863 2236078) (quad 2304693 2374720 2446176 2519074)) (n (quad 2593430 2669257 2746572 2825387) (quad 2905719 2987581 3070989 3155956)))))) (n (n (n (n (n (quad 3242498 3330628 3420361 3511711) (quad 3604692 3699318 3795603 3893560)) (n (quad 3993202 4094542 4197592 4302364) (quad 4408870 4517121 4627128 4738902))) (n (n (quad 4852453 4967791 5084926 5203867) (quad 5324623 5447203 5571615 5697867)) (n (quad 5825967 5955922 6087739 6221425) (quad 6356986 6494428 6633757 6774978)))) (n (n (n (quad 6918096 7063116 7210042 7358878) (quad 7509628 7662295 7816882 7973392)) (n (quad 8131827 8292189 8454480 8618701) (quad 8784853 8952937 9122953 9294901))) (quadraticTree 4 9468781 175812 1932))) (quadraticTree 6 12513613 206724 1932))) (quadraticTree 8 29638861 330372 1932)) (quadraticTree 9 177274573 824964 1932))
theorem rank_eq_86_41 : buildWUTables 86 41 = (baseRank_86_41, tailRank_86_41) := by
  decide +kernel
private theorem baseStats_86_41 : tailBase 86 41 = (83076, 5004685, 4120305, 326537785) := by decide +kernel
private theorem plateStats_86_41 : tailPlate 86 41 = (1932, 110341) := by decide +kernel
theorem groupStats_256_86_41 : statsWU 256 86 41 = (413448, 61498297, 22988616, 10791951877) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_257_86_41 : statsWU 257 86 41 = (415380, 61994821, 23098957, 10919558545) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_258_86_41 : statsWU 258 86 41 = (417312, 62493277, 23209298, 11048160193) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_259_86_41 : statsWU 259 86 41 = (419244, 62993665, 23319639, 11177760685) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_264_86_41 : statsWU 264 86 41 = (428904, 65524585, 23871344, 11840881045) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_265_86_41 : statsWU 265 86 41 = (430836, 66036565, 23981685, 11976555745) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_269_86_41 : statsWU 269 86 41 = (438564, 68103805, 24423049, 12529552105) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_270_86_41 : statsWU 270 86 41 = (440496, 68625445, 24533390, 12670394905) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_271_86_41 : statsWU 271 86 41 = (442428, 69149017, 24643731, 12812282917) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_272_86_41 : statsWU 272 86 41 = (444360, 69674521, 24754072, 12955220005) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_273_86_41 : statsWU 273 86 41 = (446292, 70201957, 24864413, 13099210033) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_274_86_41 : statsWU 274 86 41 = (448224, 70731325, 24974754, 13244256865) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_275_86_41 : statsWU 275 86 41 = (450156, 71262625, 25085095, 13390364365) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_276_86_41 : statsWU 276 86 41 = (452088, 71795857, 25195436, 13537536397) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_279_86_41 : statsWU 279 86 41 = (457884, 73407145, 25526459, 13985478325) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_280_86_41 : statsWU 280 86 41 = (459816, 73948105, 25636800, 14136947125) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_281_86_41 : statsWU 281 86 41 = (461748, 74490997, 25747141, 14289499777) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_282_86_41 : statsWU 282 86 41 = (463680, 75035821, 25857482, 14443140145) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_283_86_41 : statsWU 283 86 41 = (465612, 75582577, 25967823, 14597872093) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_284_86_41 : statsWU 284 86 41 = (467544, 76131265, 26078164, 14753699485) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_285_86_41 : statsWU 285 86 41 = (469476, 76681885, 26188505, 14910626185) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_286_86_41 : statsWU 286 86 41 = (471408, 77234437, 26298846, 15068656057) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_290_86_41 : statsWU 290 86 41 = (479136, 79463965, 26740210, 15711884545) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_291_86_41 : statsWU 291 86 41 = (481068, 80026177, 26850551, 15875488237) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_292_86_41 : statsWU 292 86 41 = (483000, 80590321, 26960892, 16040218285) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_293_86_41 : statsWU 293 86 41 = (484932, 81156397, 27071233, 16206078553) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)

def baseRank_87_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1979 4000 6063) (quad 10101 14220 18420 24588)) (n (quad 30873 37275 45635 54145) (quad 62805 73410 84195 95160))) (n (n (quad 108054 121155 134463 149681) (quad 165130 180810 198378 216198)) (n (quad 234270 254205 274410 294885) (quad 317195 339790 362670 387354)))) (n (n (n (quad 412335 437613 464661 492015) (quad 519675 549068 578773 608790)) (n (quad 640500 672525 704865 738855) (quad 773160 807781 844007 880548))) (n (n (quad 917405 955823 994555 1033604) (quad 1074169 1115048 1156244 1198912)) (n (quad 1241893 1285192 1329918 1374957) (quad 1420314 1467054 1514106 1561477))))) (n (n (n (n (quad 1610186 1659207 1708547 1759181) (quad 1810126 1861391 1913905 1966730)) (n (quad 2019875 2074225 2128885 2183866) (quad 2240007 2296458 2353230 2411118))) (n (n (quad 2469315 2527834 2587424 2647323) (quad 2707544 2768792 2830348 2892227)) (n (quad 2955088 3018257 3081749 3146179) (quad 3210916 3275977 3341931 3408192)))) (n (n (n (quad 3474777 3542211 3609951 3678016) (quad 3746885 3816060 3885560 3955820)) (n (quad 4026385 4097276 4168882 4240793) (quad 4313030 4385938 4459150 4532689))) (n (n (quad 4606854 4681323 4756119 4831497) (quad 4907178 4983187 5059733 5136582)) (n (quad 5213759 5291429 5369401 5447702) (quad 5526451 5605502 5684882 5764666)))))) (n (n (n (n (n (quad 5844751 5925166 6005940 6087015) (quad 6168420 6250140 6332161 6414469)) (n (quad 6497050 6579891 6662979 6746301) (quad 6829845 6913599 6997551 7081690))) (n (n (quad 7166005 7250485 7335120 7419900) (quad 7504815 7589856 7675014 7760280)) (n (quad 7845646 7931104 8016646 8102265) (quad 8187954 8273706 8359515 8445375)))) (n (n (n (quad 8531280 8617225 8703205 8789215) (quad 8875251 8961309 9047385 9133476)) (n (quad 9219579 9305691 9391810 9477934) (quad 9564061 9650190 9736320 9822450))) (quadraticTree 4 9908580 86130 0))) (quadraticTree 6 11286660 86130 0))) (quadraticTree 8 16798980 86130 0)) (quadraticTree 9 38848260 86130 0))
def tailRank_87_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70499 76633 83156))) (n (n (quad 90083 97429 105209 113437) (quad 122129 131299 140962 151133)) (n (quad 161827 173058 184842 197193) (quad 210126 223656 237798 252566))))) (n (n (n (n (quad 267976 284042 300779 318202) (quad 336326 355165 374735 395050)) (n (quad 416125 437975 460615 484059) (quad 508323 533421 559368 586179))) (n (n (quad 613869 642452 671944 702359) (quad 733712 766018 799292 833548)) (n (quad 868802 905068 942361 980696) (quad 1020088 1060551 1102101 1144752)))) (n (n (n (quad 1188519 1233417 1279461 1326665) (quad 1375045 1424615 1475390 1527385)) (n (quad 1580615 1635094 1690838 1747861) (quad 1806178 1865804 1926754 1989042))) (n (n (quad 2052684 2117694 2184087 2251878) (quad 2321082 2391713 2463787 2537318)) (n (quad 2612321 2688811 2766803 2846311) (quad 2927351 3009937 3094084 3179807)))))) (n (n (n (n (n (quad 3267121 3356040 3446580 3538755) (quad 3632580 3728070 3825239 3924101)) (n (quad 4024670 4126959 4230981 4336749) (quad 4444275 4553571 4664649 4777520))) (n (n (quad 4892195 5008685 5127000 5247150) (quad 5369145 5492994 5618706 5746290)) (n (quad 5875754 6007106 6140354 6275505) (quad 6412566 6551544 6692445 6835275)))) (n (n (n (quad 6980040 7126745 7275395 7425995) (quad 7578549 7733061 7889535 8047974)) (n (quad 8208381 8370759 8535110 8701436) (quad 8869739 9040020 9212280 9386520))) (quadraticTree 4 9562740 178200 1980))) (quadraticTree 6 12651540 209880 1980))) (quadraticTree 8 30075540 336600 1980)) (quadraticTree 9 180872340 843480 1980))
theorem rank_eq_87_44 : buildWUTables 87 44 = (baseRank_87_44, tailRank_87_44) := by
  decide +kernel
private theorem baseStats_87_44 : tailBase 87 44 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_44 : tailPlate 87 44 = (1980, 114510) := by decide +kernel
theorem groupStats_264_87_44 : statsWU 264 87 44 = (438570, 67103520, 24710730, 12132360570) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_265_87_44 : statsWU 265 87 44 = (440550, 67628220, 24825240, 12271406070) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_266_87_44 : statsWU 266 87 44 = (442530, 68154900, 24939750, 12411502950) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_267_87_44 : statsWU 267 87 44 = (444510, 68683560, 25054260, 12552655170) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_268_87_44 : statsWU 268 87 44 = (446490, 69214200, 25168770, 12694866690) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_269_87_44 : statsWU 269 87 44 = (448470, 69746820, 25283280, 12838141470) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_270_87_44 : statsWU 270 87 44 = (450450, 70281420, 25397790, 12982483470) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_271_87_44 : statsWU 271 87 44 = (452430, 70818000, 25512300, 13127896650) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_272_87_44 : statsWU 272 87 44 = (454410, 71356560, 25626810, 13274384970) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_273_87_44 : statsWU 273 87 44 = (456390, 71897100, 25741320, 13421952390) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_274_87_44 : statsWU 274 87 44 = (458370, 72439620, 25855830, 13570602870) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_275_87_44 : statsWU 275 87 44 = (460350, 72984120, 25970340, 13720340370) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_276_87_44 : statsWU 276 87 44 = (462330, 73530600, 26084850, 13871168850) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_277_87_44 : statsWU 277 87 44 = (464310, 74079060, 26199360, 14023092270) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_278_87_44 : statsWU 278 87 44 = (466290, 74629500, 26313870, 14176114590) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_279_87_44 : statsWU 279 87 44 = (468270, 75181920, 26428380, 14330239770) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_280_87_44 : statsWU 280 87 44 = (470250, 75736320, 26542890, 14485471770) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_281_87_44 : statsWU 281 87 44 = (472230, 76292700, 26657400, 14641814550) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_282_87_44 : statsWU 282 87 44 = (474210, 76851060, 26771910, 14799272070) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_283_87_44 : statsWU 283 87 44 = (476190, 77411400, 26886420, 14957848290) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_284_87_44 : statsWU 284 87 44 = (478170, 77973720, 27000930, 15117547170) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_285_87_44 : statsWU 285 87 44 = (480150, 78538020, 27115440, 15278372670) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_286_87_44 : statsWU 286 87 44 = (482130, 79104300, 27229950, 15440328750) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_287_87_44 : statsWU 287 87 44 = (484110, 79672560, 27344460, 15603419370) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_294_87_44 : statsWU 294 87 44 = (497970, 83705820, 28146030, 16777153470) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)

def baseRank_105_49 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2849 5746 8697) (quad 14487 20376 26365 35185)) (n (quad 44148 53258 65185 77299) (quad 89602 104707 120039 135600))) (n (n (quad 153945 172554 191429 213067) (quad 235003 257239 282214 307518)) (n (quad 333153 361500 390204 419267) (quad 451012 483139 515650 550810)))) (n (n (n (quad 586374 622344 660927 699933) (quad 739364 781369 823813 866698)) (n (quad 912115 957984 1004307 1053117) (quad 1102389 1152125 1204300 1256944))) (n (n (quad 1310059 1365562 1421538 1477990) (quad 1536777 1596041 1655784 1717810)) (n (quad 1780314 1843302 1908517 1974214) (quad 2040395 2108751 2177587 2246912))))) (n (n (n (n (quad 2318353 2390278 2462690 2537166) (quad 2612123 2687572 2765026 2842965)) (n (quad 2921394 3001776 3082640 3163999) (quad 3247252 3330991 3415223 3501297))) (n (n (quad 3587854 3674909 3763747 3853072) (quad 3942893 4034445 4126481 4219018)) (n (quad 4313227 4407924 4503120 4599936) (quad 4697237 4795042 4894408 4994263)))) (n (n (n (quad 5094620 5196486 5298838 5401697) (quad 5506006 5610805 5716109 5822811)) (n (quad 5930000 6037699 6146737 6256266) (quad 6366303 6477627 6589439 6701764))) (n (n (quad 6815317 6929362 7043918 7159650) (quad 7275871 7392608 7510462 7628809)) (n (quad 7747670 7867596 7988012 8108947) (quad 8230888 8353323 8476275 8600181)))))) (n (n (n (n (n (quad 8724578 8849497 8975311 9101620) (quad 9228449 9356121 9484285 9612974)) (n (quad 9742447 9872416 10002908 10134132) (quad 10265849 10398094 10531012 10664427))) (n (n (quad 10798368 10932930 11067986 11203573) (quad 11339722 11476369 11613545 11751231)) (n (quad 11889413 12028072 12167240 12306852) (quad 12446940 12587486 12728475 12869889)))) (n (n (n (quad 13011761 13154025 13296714 13439811) (quad 13583300 13727165 13871390 14015960)) (n (quad 14160860 14306075 14451591 14597394) (quad 14743470 14889806 15036389 15183206))) (n (n (quad 15330245 15477494 15624941 15772575) (quad 15920385 16068360 16216490 16364765)) (n (quad 16513175 16661711 16810364 16959125) (quad 17107986 17256939 17405976 17555090))))) (n (n (n (n (quad 17704274 17853521 18002825 18152180) (quad 18301580 18451020 18600495 18750000)) (n (quad 18899531 19049084 19198655 19348241) (quad 19497839 19647446 19797060 19946679))) (n (n (quad 20096301 20245925 20395550 20545175) (quad 20694800 20844425 20994050 21143675)) (n (quad 21293300 21442925 21592550 21742175) (quad 21891800 22041425 22191050 22340675)))) (quadraticTree 5 22490300 149625 0)))) (quadraticTree 8 27278300 149625 0)) (quadraticTree 9 65582300 149625 0))
def tailRank_105_49 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113525) (quad 122262 131491 141230 151495)) (n (quad 162305 173675 185625 198170) (quad 211330 225120 239561 254667))))) (n (n (n (n (quad 270460 286954 304170 322123) (quad 340834 360317 380594 401679)) (n (quad 423593 446351 469974 494476) (quad 519879 546197 573451 601656))) (n (n (quad 630833 660996 692167 724360) (quad 757596 791890 827263 863729)) (n (quad 901310 940020 979880 1020905) (quad 1063116 1106527 1151160 1197029)))) (n (n (n (quad 1244155 1292553 1342244 1393242) (quad 1445569 1499239 1554273 1610686)) (n (quad 1668499 1727726 1788389 1850502) (quad 1914086 1979156 2045733 2113831))) (n (n (quad 2183472 2254670 2327446 2401815) (quad 2477798 2555409 2634670 2715595)) (n (quad 2798205 2882515 2968546 3056312) (quad 3145835 3237129 3330215 3425108)))))) (n (n (n (n (n (quad 3521829 3620392 3720819 3823124) (quad 3927328 4033446 4141499 4251501)) (n (quad 4363474 4477432 4593396 4711381) (quad 4831408 4953491 5077652 5203905))) (n (n (quad 5332271 5462765 5595408 5730214) (quad 5867205 6006395 6147805 6291450)) (n (quad 6437350 6585520 6735980 6888745) (quad 7043834 7201263 7361050 7523211)))) (n (n (n (quad 7687764 7854725 8024111 8195939) (quad 8370225 8546985 8726235 8907990)) (n (quad 9092265 9279075 9468434 9660356) (quad 9854855 10051944 10251636 10453944))) (n (n (quad 10658880 10866456 11076684 11289575) (quad 11505140 11723390 11944335 12167985)) (n (quad 12394350 12623439 12855261 13089825) (quad 13327139 13567211 13810049 14055660))))) (n (n (n (n (quad 14304051 14555229 14809200 15065970) (quad 15325545 15587930 15853130 16121150)) (n (quad 16391994 16665666 16942170 17221509) (quad 17503686 17788704 18076565 18367271))) (n (n (quad 18660824 18957225 19256475 19558575) (quad 19863525 20171325 20481975 20795475)) (n (quad 21111825 21431025 21753075 22077975) (quad 22405725 22736325 23069775 23406075)))) (quadraticTree 5 23745225 342000 2850)))) (quadraticTree 8 36102825 433200 2850)) (quadraticTree 9 240026025 1162800 2850))
theorem rank_eq_105_49 : buildWUTables 105 49 = (baseRank_105_49, tailRank_105_49) := by
  decide +kernel
private theorem baseStats_105_49 : tailBase 105 49 = (149625, 11025700, 9062900, 879542300) := by decide +kernel
private theorem plateStats_105_49 : tailPlate 105 49 = (2850, 198625) := by decide +kernel
theorem groupStats_277_105_49 : statsWU 277 105 49 = (642675, 105198250, 43425025, 20096166050) :=
  statsWU_of_cached (by decide) baseStats_105_49 plateStats_105_49 (by decide +kernel)
theorem groupStats_278_105_49 : statsWU 278 105 49 = (645525, 105990550, 43623650, 20316425450) :=
  statsWU_of_cached (by decide) baseStats_105_49 plateStats_105_49 (by decide +kernel)
theorem groupStats_336_105_49 : statsWU 336 105 49 = (810825, 156820300, 55143900, 35992898900) :=
  statsWU_of_cached (by decide) baseStats_105_49 plateStats_105_49 (by decide +kernel)

def baseRank_106_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2914 5879 8896) (quad 14822 20848 26975 36003)) (n (quad 45177 54498 66709 79109) (quad 91699 107165 122860 138785))) (n (n (quad 157569 176619 195936 218092) (quad 240548 263305 288878 314782)) (n (quad 341018 370044 399429 429174) (quad 461680 494570 527845 563849)))) (n (n (n (quad 600259 637076 676587 716523) (quad 756885 799903 843362 887263)) (n (quad 933779 980749 1028174 1078170) (quad 1128630 1179555 1233004 1286924))) (n (n (quad 1341316 1398182 1455523 1513340) (quad 1573578 1634292 1695484 1759042)) (n (quad 1823077 1887590 1954415 2021716) (quad 2089497 2159534 2230048 2301042))))) (n (n (n (n (quad 2374238 2447910 2522064 2598364) (quad 2675141 2752400 2831751 2911578)) (n (quad 2991889 3074236 3157060 3240368) (quad 3325658 3411424 3497676 3585854))) (n (n (quad 3674509 3763650 3854663 3946152) (quad 4038129 4131922 4226192 4320950)) (n (quad 4417470 4514466 4611952 4711144) (quad 4810813 4910972 5012783 5115070)))) (n (n (n (quad 5217849 5322224 5427076 5532420) (quad 5639306 5746668 5854524 5963866)) (n (quad 6073685 6183998 6295743 6407964) (quad 6520681 6634774 6749344 6864410))) (n (n (quad 6980798 7097662 7215024 7333652) (quad 7452757 7572360 7693175 7814466)) (n (quad 7936257 8059204 8182628 8306552) (quad 8431578 8557080 8683084 8810134)))))) (n (n (n (n (n (quad 8937661 9065690 9194711 9324208) (quad 9454209 9585146 9716560 9848478)) (n (quad 9981278 10114554 10248336 10382944) (quad 10518029 10653620 10789983 10926822))) (n (n (quad 11064169 11202232 11340772 11479820) (quad 11619530 11759716 11900412 12041714)) (n (quad 12183493 12325782 12468623 12611940) (quad 12755769 12900094 13044896 13190210)))) (n (n (n (quad 13335966 13482199 13628891 13776025) (quad 13923584 14071551 14219910 14368645)) (n (quad 14517740 14667180 14816950 14967035) (quad 15117421 15268094 15419040 15570246))) (n (n (quad 15721699 15873386 16025295 16177414) (quad 16329731 16482235 16634915 16787760)) (n (quad 16940760 17093905 17247185 17400591) (quad 17554114 17707745 17861476 18015299))))) (n (n (n (n (quad 18169206 18323190 18477244 18631361) (quad 18785535 18939760 19094030 19248340)) (n (quad 19402685 19557060 19711461 19865884) (quad 20020325 20174781 20329249 20483726))) (n (n (quad 20638210 20792699 20947191 21101685) (quad 21256180 21410675 21565170 21719665)) (n (quad 21874160 22028655 22183150 22337645) (quad 22492140 22646635 22801130 22955625)))) (quadraticTree 5 23110120 154495 0)))) (quadraticTree 8 28053960 154495 0)) (quadraticTree 9 67604680 154495 0))
def tailRank_106_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141245 151522)) (n (quad 162347 173739 185715 198294) (quad 211493 225331 239825 254994))))) (n (n (n (n (quad 270855 287427 304727 322774) (quad 341585 361179 381573 402786)) (n (quad 424835 447739 471515 496182) (quad 521757 548259 575705 604114))) (n (n (quad 633503 663891 695295 727734) (quad 761225 795787 831437 868194)) (n (quad 906075 945099 985283 1026646) (quad 1069205 1112979 1157985 1204242)))) (n (n (n (quad 1251767 1300579 1350695 1402134) (quad 1454913 1509051 1564565 1621474)) (n (quad 1679795 1739547 1800747 1863414) (quad 1927565 1993219 2060393 2129106))) (n (n (quad 2199375 2271219 2344655 2419702) (quad 2496377 2574699 2654685 2736354)) (n (quad 2819723 2904811 2991635 3080214) (quad 3170565 3262707 3356657 3452434)))))) (n (n (n (n (n (quad 3550055 3649539 3750903 3854166) (quad 3959345 4066459 4175525 4286562)) (n (quad 4399587 4514619 4631675 4750774) (quad 4871933 4995171 5120505 5247954))) (n (n (quad 5377535 5509267 5643167 5779254) (quad 5917545 6058059 6200813 6345826)) (n (quad 6493115 6642699 6794595 6948822) (quad 7105397 7264339 7425665 7589394)))) (n (n (n (quad 7755543 7924130 8095173 8268689) (quad 8444695 8623208 8804244 8987819)) (n (quad 9173949 9362649 9553934 9747819) (quad 9944318 10143445 10345214 10549638))) (n (n (quad 10756730 10966503 11178969 11394140) (quad 11612028 11832644 12055999 12282104)) (n (quad 12510969 12742604 12977019 13214223) (quad 13454225 13697034 13942658 14191105))))) (n (n (n (n (quad 14442383 14696499 14953460 15213273) (quad 15475944 15741479 16009884 16281164)) (n (quad 16555324 16832369 17112303 17395130) (quad 17680854 17969478 18261005 18555438))) (n (n (quad 18852779 19153030 19456193 19762269) (quad 20071259 20383164 20697984 21015719)) (n (quad 21336369 21659934 21986414 22315809) (quad 22648119 22983344 23321484 23662539)))) (quadraticTree 5 24006509 346885 2915)))) (quadraticTree 8 36552669 440165 2915)) (quadraticTree 9 244380509 1186405 2915))
theorem rank_eq_106_52 : buildWUTables 106 52 = (baseRank_106_52, tailRank_106_52) := by
  decide +kernel
private theorem baseStats_106_52 : tailBase 106 52 = (154495, 11496760, 9473803, 925978900) := by decide +kernel
private theorem plateStats_106_52 : tailPlate 106 52 = (2915, 205481) := by decide +kernel
theorem groupStats_291_106_52 : statsWU 291 106 52 = (696685, 119121475, 47693269, 23852573415) :=
  statsWU_of_cached (by decide) baseStats_106_52 plateStats_106_52 (by decide +kernel)
theorem groupStats_292_106_52 : statsWU 292 106 52 = (699600, 119972655, 47898750, 24101117975) :=
  statsWU_of_cached (by decide) baseStats_106_52 plateStats_106_52 (by decide +kernel)
theorem groupStats_376_106_52 : statsWU 376 106 52 = (944460, 201878325, 65159154, 51642521865) :=
  statsWU_of_cached (by decide) baseStats_106_52 plateStats_106_52 (by decide +kernel)

end Koala7000.Anchor25QCert
