import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_52_22 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 712 1445 2206) (quad 3668 5176 6731 8979)) (n (quad 11290 13669 16726 19864) (quad 23085 26969 30947 35022))) (n (n (quad 39741 44565 49497 55051) (quad 60718 66501 72881 79379)) (n (quad 85999 93189 100502 107941) (quad 115924 124032 132272 141026)))) (n (n (n (quad 149910 158927 168432 178066) (quad 187839 198067 208429 218928)) (n (quad 229856 240915 252117 263714) (quad 275447 287321 299564 311940))) (n (n (quad 324463 337321 350317 363458) (quad 376908 390493 404229 418240)) (n (quad 432391 446691 461240 475926) (quad 490767 505823 521021 536372))))) (n (n (n (n (quad 551912 567591 583429 599422) (quad 615559 631853 648276 664841)) (n (quad 681538 698362 715303 732375) (quad 749549 766839 784236 801734))) (n (n (quad 819324 837021 854795 872661) (quad 890611 908638 926735 944895)) (n (quad 963112 981380 999693 1018046) (quad 1036434 1054852 1073296 1091762)))) (n (n (n (quad 1110246 1128745 1147256 1165776) (quad 1184303 1202835 1221370 1239907)) (n (quad 1258445 1276983 1295521 1314059) (quad 1332597 1351135 1369673 1388211))) (quadraticTree 4 1406749 18538 0)))) (quadraticTree 7 1703357 18538 0)) (quadraticTree 8 4076221 18538 0)) (quadraticTree 9 8821949 18538 0))
def tailRank_52_22 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6785 7872 9082 10424) (quad 11905 13535 15320 17271)))) (n (n (n (quad 19394 21700 24195 26891) (quad 29793 32914 36259 39841)) (n (quad 43665 47744 52083 56695) (quad 61585 66766 72243 78029))) (n (n (quad 84129 90556 97315 104419) (quad 111873 119690 127875 136441)) (n (quad 145393 154744 164499 174671) (quad 185265 196294 207763 219685))))) (n (n (n (n (quad 232065 244916 258243 272059) (quad 286369 301186 316515 332368)) (n (quad 348751 365675 383146 401175) (quad 419768 438935 458683 479021))) (n (n (quad 499956 521497 543651 566426) (quad 589830 613870 638553 663886)) (n (quad 689875 716526 743845 771837) (quad 800507 829860 859900 890631)))) (n (n (n (quad 922057 954181 987006 1020535) (quad 1054770 1089713 1125366 1161730)) (n (quad 1198806 1236595 1275097 1314312) (quad 1354240 1394881 1436235 1478302))) (quadraticTree 4 1521082 43493 713)))) (quadraticTree 7 2302530 54901 713)) (quadraticTree 8 15125122 146165 713)) (quadraticTree 9 75815682 328693 713))
theorem rank_eq_52_22 : buildWUTables 52 22 = (baseRank_52_22, tailRank_52_22) := by
  decide +kernel
private theorem baseStats_52_22 : tailBase 52 22 = (18538, 669507, 544870, 26266207) := by decide +kernel
private theorem plateStats_52_22 : tailPlate 52 22 = (713, 24357) := by decide +kernel
theorem groupStats_160_52_22 : statsWU 160 52 22 = (96255, 8907509, 3199783, 976434249) :=
  statsWU_of_cached (by decide) baseStats_52_22 plateStats_52_22 (by decide +kernel)

def baseRank_53_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 753 1530 2333) (quad 3883 5480 7125 9509)) (n (quad 11960 14478 17724 21054) (quad 24467 28594 32819 37140))) (n (n (quad 42158 47285 52518 58428) (quad 64455 70595 77389 84305)) (n (quad 91338 98999 106784 114688) (quad 123192 131822 140571 149893)))) (n (n (n (quad 159340 168908 179019 189257) (quad 199615 210489 221489 232611)) (n (quad 244219 255955 267812 280128) (quad 292571 305137 318132 331256))) (n (n (quad 344502 358150 371926 385826) (quad 400098 414500 429025 443895)) (n (quad 458894 474018 489457 505027) (quad 520721 536703 552815 569053))))) (n (n (n (n (quad 585549 602177 618930 635914) (quad 653029 670271 687714 705290)) (n (quad 722992 740868 758876 777012) (quad 795292 813706 832247 850905))) (n (n (quad 869697 888589 907598 926715) (quad 945932 965241 984634 1004104)) (n (quad 1023644 1043247 1062907 1082618) (quad 1102374 1122170 1142001 1161862)))) (n (n (n (quad 1181749 1201658 1221585 1241527) (quad 1261481 1281444 1301414 1321389)) (n (quad 1341367 1361347 1381328 1401309) (quad 1421290 1441271 1461252 1481233))) (quadraticTree 4 1501214 19981 0)))) (quadraticTree 7 1820910 19981 0)) (quadraticTree 8 4378478 19981 0)) (quadraticTree 9 9493614 19981 0))
def tailRank_53_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10439) (quad 11932 13577 15384 17361)))) (n (n (n (quad 19519 21865 24410 27162) (quad 30131 33325 36755 40428)) (n (quad 44355 48544 53005 57746) (quad 62778 68108 73747 79703))) (n (n (quad 85986 92604 99568 106885) (quad 114566 122619 131054 139879)) (n (quad 149105 158739 168792 179272) (quad 190189 201551 213369 225650))))) (n (n (n (n (quad 238405 251642 265371 279600) (quad 294340 309598 325385 341709)) (n (quad 358580 376006 393998 412563) (quad 431712 451453 471796 492749))) (n (n (quad 514322 536523 559361 582845) (quad 606983 631783 657253 683400)) (n (quad 710231 737753 765972 794894) (quad 824525 854870 885934 917722)))) (n (n (n (quad 950238 983486 1017470 1052193) (quad 1087658 1123868 1160825 1198531)) (n (quad 1236988 1276197 1316159 1356875) (quad 1398345 1440569 1483547 1527279))) (quadraticTree 4 1571765 45240 754)))) (quadraticTree 7 2386085 57304 754)) (quadraticTree 8 15849509 153816 754)) (quadraticTree 9 79836965 346840 754))
theorem rank_eq_53_25 : buildWUTables 53 25 = (baseRank_53_25, tailRank_53_25) := by
  decide +kernel
private theorem baseStats_53_25 : tailBase 53 25 = (19981, 736658, 606554, 29474614) := by decide +kernel
private theorem plateStats_53_25 : tailPlate 53 25 = (754, 26481) := by decide +kernel
theorem groupStats_150_53_25 : statsWU 150 53 25 = (93873, 8236696, 3201692, 849860544) :=
  statsWU_of_cached (by decide) baseStats_53_25 plateStats_53_25 (by decide +kernel)
theorem groupStats_196_53_25 : statsWU 196 53 25 = (128557, 14254370, 4419818, 1900040038) :=
  statsWU_of_cached (by decide) baseStats_53_25 plateStats_53_25 (by decide +kernel)
theorem groupStats_197_53_25 : statsWU 197 53 25 = (129311, 14402908, 4446299, 1929302024) :=
  statsWU_of_cached (by decide) baseStats_53_25 plateStats_53_25 (by decide +kernel)
theorem groupStats_198_53_25 : statsWU 198 53 25 = (130065, 14552200, 4472780, 1958861840) :=
  statsWU_of_cached (by decide) baseStats_53_25 plateStats_53_25 (by decide +kernel)
theorem groupStats_199_53_25 : statsWU 199 53 25 = (130819, 14702246, 4499261, 1988720994) :=
  statsWU_of_cached (by decide) baseStats_53_25 plateStats_53_25 (by decide +kernel)
theorem groupStats_200_53_25 : statsWU 200 53 25 = (131573, 14853046, 4525742, 2018880994) :=
  statsWU_of_cached (by decide) baseStats_53_25 plateStats_53_25 (by decide +kernel)
theorem groupStats_201_53_25 : statsWU 201 53 25 = (132327, 15004600, 4552223, 2049343348) :=
  statsWU_of_cached (by decide) baseStats_53_25 plateStats_53_25 (by decide +kernel)

def baseRank_54_28 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 783 1592 2426) (quad 4039 5701 7410 9891)) (n (quad 12441 15057 18435 21899) (quad 25445 29740 34135 38625))) (n (n (quad 43848 49182 54621 60774) (quad 67046 73430 80506 87706)) (n (quad 95022 103005 111114 119340) (quad 128205 137196 146304 156023)))) (n (n (n (quad 165868 175830 186375 197046) (quad 207834 219177 230646 242232)) (n (quad 254345 266584 278940 291795) (quad 304776 317874 331443 345138))) (n (n (quad 358950 373205 387586 402084) (quad 416997 432036 447192 462735)) (n (quad 478404 494190 510335 526606) (quad 542994 559713 576558 593520))))) (n (n (n (n (quad 610785 628176 645684 663467) (quad 681376 699402 717675 736074)) (n (quad 754590 773325 792186 811164) (quad 830333 849628 869040 888615))) (n (n (quad 908316 928134 948087 968166) (quad 988362 1008666 1029070 1049566)) (n (quad 1070146 1090803 1111530 1132320) (quad 1153167 1174065 1195008 1215991)))) (n (n (n (quad 1237009 1258057 1279131 1300227) (quad 1321341 1342470 1363611 1384761)) (n (quad 1405918 1427080 1448245 1469412) (quad 1490580 1511748 1532916 1554084))) (quadraticTree 4 1575252 21168 0)))) (quadraticTree 7 1913940 21168 0)) (quadraticTree 8 4623444 21168 0)) (quadraticTree 9 10042452 21168 0))
def tailRank_54_28 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13584 15396 17381)))) (n (n (n (quad 19548 21906 24465 27234) (quad 30222 33439 36894 40596)) (n (quad 44555 48780 53280 58065) (quad 63144 68526 74221 80238))) (n (n (quad 86586 93275 100314 107712) (quad 115479 123624 132156 141085)) (n (quad 150420 160170 170345 180954) (quad 192006 203511 215478 227916))))) (n (n (n (n (quad 240835 254244 268152 282569) (quad 297504 312966 328965 345510)) (n (quad 362610 380275 398514 417336) (quad 436751 456768 477396 498645))) (n (n (quad 520524 543042 566209 590034) (quad 614526 639694 665546 692090)) (n (quad 719334 747285 775950 805336) (quad 835449 866295 897880 930209)))) (n (n (n (quad 963287 997119 1031709 1067061) (quad 1103179 1140066 1177725 1216159)) (n (quad 1255370 1295360 1336131 1377684) (quad 1420020 1463140 1507044 1551732))) (quadraticTree 4 1597204 46256 784)))) (quadraticTree 7 2431380 58800 784)) (quadraticTree 8 16330132 159152 784)) (quadraticTree 9 82662804 359856 784))
theorem rank_eq_54_28 : buildWUTables 54 28 = (baseRank_54_28, tailRank_54_28) := by
  decide +kernel
private theorem baseStats_54_28 : tailBase 54 28 = (21168, 795564, 656334, 32441724) := by decide +kernel
private theorem plateStats_54_28 : tailPlate 54 28 = (784, 28098) := by decide +kernel
theorem groupStats_209_54_28 : statsWU 209 54 28 = (143472, 16878540, 5039622, 2395375388) :=
  statsWU_of_cached (by decide) baseStats_54_28 plateStats_54_28 (by decide +kernel)
theorem groupStats_210_54_28 : statsWU 210 54 28 = (144256, 17043180, 5067720, 2429949788) :=
  statsWU_of_cached (by decide) baseStats_54_28 plateStats_54_28 (by decide +kernel)

def baseRank_72_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1359 2750 4178) (quad 6956 9800 12711 16964)) (n (quad 21311 25755 31528 37422) (quad 43439 50770 58246 65868))) (n (n (quad 74786 83870 93120 103645) (quad 114354 125246 137389 149731)) (n (quad 162270 176033 190007 204189) (quad 219565 235161 250973 267946)))) (n (n (n (quad 285145 302565 321110 339885) (quad 358884 378972 399292 419840)) (n (quad 441438 463272 485334 508410) (quad 531721 555264 579779 604533))) (n (n (quad 629517 655437 681594 707985) (quad 735270 762796 790554 819170)) (n (quad 848025 877116 907023 937173) (quad 967557 998721 1030126 1061769))))) (n (n (n (n (quad 1094150 1126776 1159638 1193202) (quad 1227009 1261056 1295763 1330717)) (n (quad 1365909 1401725 1437786 1474089) (quad 1510974 1548108 1585482 1623402))) (n (n (quad 1661569 1699980 1738895 1778061) (quad 1817469 1857345 1897470 1937841)) (n (quad 1978638 2019688 2060982 2102666) (quad 2144601 2186784 2229315 2272101)))) (n (n (n (quad 2315133 2358477 2402074 2445921) (quad 2490038 2534412 2579034 2623890)) (n (quad 2669002 2714326 2759883 2805661) (quad 2851650 2897837 2944245 2990829))) (n (n (quad 3037611 3084580 3131725 3179035) (quad 3226500 3274110 3321855 3369726)) (n (quad 3417714 3465810 3514006 3562294) (quad 3610666 3659115 3707634 3756216)))))) (n (n (n (n (n (quad 3804855 3853545 3902280 3951055) (quad 3999865 4048705 4097571 4146459)) (n (quad 4195365 4244286 4293219 4342161) (quad 4391110 4440064 4489021 4537980))) (quadraticTree 4 4586940 48960 0)) (quadraticTree 5 5370300 48960 0)) (quadraticTree 6 6937020 48960 0))) (quadraticTree 8 10070460 48960 0)) (quadraticTree 9 22604220 48960 0))
def tailRank_72_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27338) (quad 30378 33662 37203 41011)) (n (quad 45100 49480 54165 59165) (quad 64495 70164 76188 82576))) (n (n (quad 89343 96499 104059 112032) (quad 120434 129274 138567 148323)) (n (quad 158557 169278 180502 192238) (quad 204501 217301 230653 244566))))) (n (n (n (n (quad 259056 274132 289809 306097) (quad 323011 340560 358760 377620)) (n (quad 397155 417375 438295 459924) (quad 482278 505366 529203 553799))) (n (n (quad 579169 605322 632274 660034) (quad 688617 718033 748297 779418)) (n (quad 811412 844288 878061 912741) (quad 948343 984876 1022356 1060792)))) (n (n (n (quad 1100199 1140587 1181971 1224360) (quad 1267770 1312210 1357695 1404235)) (n (quad 1451844 1500532 1550313 1601197) (quad 1653197 1706324 1760590 1816006))) (n (n (quad 1872584 1930335 1989270 2049400) (quad 2110735 2173285 2237060 2302069)) (n (quad 2368321 2435825 2504589 2574621) (quad 2645929 2718520 2792401 2867579)))))) (n (n (n (n (n (quad 2944060 3021850 3100955 3181380) (quad 3263130 3346210 3430624 3516376)) (n (quad 3603470 3691909 3781696 3872834) (quad 3965325 4059171 4154374 4250935))) (quadraticTree 4 4348855 99280 1360)) (quadraticTree 5 6100535 121040 1360)) (quadraticTree 6 10648375 164560 1360))) (quadraticTree 8 23921975 251600 1360)) (quadraticTree 9 132721975 599760 1360))
theorem rank_eq_72_33 : buildWUTables 72 33 = (baseRank_72_33, tailRank_72_33) := by
  decide +kernel
private theorem baseStats_72_33 : tailBase 72 33 = (48960, 2463300, 2022660, 134339100) := by decide +kernel
private theorem plateStats_72_33 : tailPlate 72 33 = (1360, 64855) := by decide +kernel
theorem groupStats_180_72_33 : statsWU 180 72 33 = (197200, 21141540, 9091855, 2634554940) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_181_72_33 : statsWU 181 72 33 = (198560, 21387700, 9156710, 2679109900) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_182_72_33 : statsWU 182 72 33 = (199920, 21635220, 9221565, 2724158540) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_183_72_33 : statsWU 183 72 33 = (201280, 21884100, 9286420, 2769703580) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_184_72_33 : statsWU 184 72 33 = (202640, 22134340, 9351275, 2815747740) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_185_72_33 : statsWU 185 72 33 = (204000, 22385940, 9416130, 2862293740) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_186_72_33 : statsWU 186 72 33 = (205360, 22638900, 9480985, 2909344300) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_187_72_33 : statsWU 187 72 33 = (206720, 22893220, 9545840, 2956902140) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_188_72_33 : statsWU 188 72 33 = (208080, 23148900, 9610695, 3004969980) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_189_72_33 : statsWU 189 72 33 = (209440, 23405940, 9675550, 3053550540) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_190_72_33 : statsWU 190 72 33 = (210800, 23664340, 9740405, 3102646540) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_191_72_33 : statsWU 191 72 33 = (212160, 23924100, 9805260, 3152260700) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_192_72_33 : statsWU 192 72 33 = (213520, 24185220, 9870115, 3202395740) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_193_72_33 : statsWU 193 72 33 = (214880, 24447700, 9934970, 3253054380) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_194_72_33 : statsWU 194 72 33 = (216240, 24711540, 9999825, 3304239340) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_195_72_33 : statsWU 195 72 33 = (217600, 24976740, 10064680, 3355953340) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_196_72_33 : statsWU 196 72 33 = (218960, 25243300, 10129535, 3408199100) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_197_72_33 : statsWU 197 72 33 = (220320, 25511220, 10194390, 3460979340) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_198_72_33 : statsWU 198 72 33 = (221680, 25780500, 10259245, 3514296780) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_199_72_33 : statsWU 199 72 33 = (223040, 26051140, 10324100, 3568154140) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_200_72_33 : statsWU 200 72 33 = (224400, 26323140, 10388955, 3622554140) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_207_72_33 : statsWU 207 72 33 = (233920, 28265220, 10842940, 4018776540) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_246_72_33 : statsWU 246 72 33 = (286960, 40305300, 13372285, 6758593100) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_247_72_33 : statsWU 247 72 33 = (288320, 40641220, 13437140, 6841565340) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_248_72_33 : statsWU 248 72 33 = (289680, 40978500, 13501995, 6925210780) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_249_72_33 : statsWU 249 72 33 = (291040, 41317140, 13566850, 7009532140) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_250_72_33 : statsWU 250 72 33 = (292400, 41657140, 13631705, 7094532140) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_260_72_33 : statsWU 260 72 33 = (306000, 45131940, 14280255, 7982455740) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_261_72_33 : statsWU 261 72 33 = (307360, 45486900, 14345110, 8075100300) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_262_72_33 : statsWU 262 72 33 = (308720, 45843220, 14409965, 8168456140) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_263_72_33 : statsWU 263 72 33 = (310080, 46200900, 14474820, 8262525980) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_264_72_33 : statsWU 264 72 33 = (311440, 46559940, 14539675, 8357312540) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_265_72_33 : statsWU 265 72 33 = (312800, 46920340, 14604530, 8452818540) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_268_72_33 : statsWU 268 72 33 = (316880, 48009700, 14799095, 8743680380) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_269_72_33 : statsWU 269 72 33 = (318240, 48375540, 14863950, 8842091340) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_270_72_33 : statsWU 270 72 33 = (319600, 48742740, 14928805, 8941235340) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)

def baseRank_73_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1405 2845 4320) (quad 7196 10139 13149 17553)) (n (quad 22053 26649 32629 38731) (quad 44955 52550 60290 68175))) (n (n (quad 77415 86820 96390 107296) (quad 118384 129654 142238 155018)) (n (quad 167994 182259 196731 211410) (quad 227350 243505 259875 277475)))) (n (n (n (quad 295295 313335 332571 352029) (quad 371709 392548 413609 434892)) (n (quad 457297 479923 502772 526705) (quad 550859 575236 600660 626304))) (n (n (quad 652172 679049 706146 733467) (quad 761760 790272 819009 848680)) (n (quad 878570 908685 939697 970927) (quad 1002383 1034698 1067231 1099990))))) (n (n (n (n (quad 1133571 1167369 1201394 1236203) (quad 1271229 1306482 1342482 1378698)) (n (quad 1415142 1452295 1489664 1527261) (quad 1565530 1604014 1642727 1682074))) (n (n (quad 1721636 1761427 1801815 1842417) (quad 1883249 1924640 1966245 2008080)) (n (quad 2050437 2093007 2135808 2179093) (quad 2222591 2266320 2310496 2354884)))) (n (n (n (quad 2399504 2444533 2489774 2535247) (quad 2581092 2627148 2673437 2720060)) (n (quad 2766894 2813961 2861325 2908899) (quad 2956707 3004774 3053051 3101562))) (n (n (quad 3150295 3199238 3248379 3297707) (quad 3347211 3396880 3446704 3496673)) (n (quad 3546777 3597007 3647354 3697809) (quad 3748364 3799011 3849742 3900550)))))) (n (n (n (n (n (quad 3951428 4002369 4053367 4104416) (quad 4155510 4206644 4257813 4309012)) (n (quad 4360237 4411484 4462749 4514029) (quad 4565321 4616622 4667930 4719243))) (n (n (quad 4770559 4821877 4873196 4924515) (quad 4975834 5027153 5078472 5129791)) (n (quad 5181110 5232429 5283748 5335067) (quad 5386386 5437705 5489024 5540343)))) (quadraticTree 5 5591662 51319 0)) (quadraticTree 6 7233870 51319 0))) (quadraticTree 8 10518286 51319 0)) (quadraticTree 9 23655950 51319 0))
def tailRank_73_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37218 41038)) (n (quad 45142 49543 54253 59285) (quad 64651 70364 76436 82880))) (n (n (quad 89708 96933 104567 112623) (quad 121113 130050 139446 149314)) (n (quad 159666 170515 181873 193753) (quad 206167 219128 232648 246740))))) (n (n (n (n (quad 261416 276689 292571 309075) (quad 326213 343998 362442 381558)) (n (quad 401358 421855 443061 464989) (quad 487651 511060 535228 560168))) (n (n (quad 585892 612413 639743 667895) (quad 696881 726714 757406 788970)) (n (quad 821418 854763 889017 924193) (quad 960303 997360 1035376 1074364)))) (n (n (n (quad 1114336 1155305 1197283 1240283) (quad 1284317 1329398 1375538 1422750)) (n (quad 1471046 1520439 1570941 1622565) (quad 1675323 1729228 1784292 1840528))) (n (n (quad 1897948 1956564 2016388 2077431) (quad 2139704 2203218 2267983 2334009)) (n (quad 2401306 2469883 2539749 2610913) (quad 2683383 2757167 2832273 2908708)))))) (n (n (n (n (n (quad 2986479 3065593 3146056 3227874) (quad 3311053 3395598 3481514 3568806)) (n (quad 3657478 3747534 3838978 3931813) (quad 4026042 4121668 4218693 4317119))) (n (n (quad 4416948 4518181 4620819 4724863) (quad 4830313 4937169 5045431 5155099)) (n (quad 5266173 5378653 5492539 5607831) (quad 5724529 5842633 5962143 6083059)))) (quadraticTree 5 6205381 123728 1406)) (quadraticTree 6 10862053 168720 1406))) (quadraticTree 8 24494629 258704 1406)) (quadraticTree 9 136614693 618640 1406))
theorem rank_eq_73_36 : buildWUTables 73 36 = (baseRank_73_36, tailRank_73_36) := by
  decide +kernel
private theorem baseStats_73_36 : tailBase 73 36 = (51319, 2619378, 2159616, 144871428) := by decide +kernel
private theorem plateStats_73_36 : tailPlate 73 36 = (1406, 68191) := by decide +kernel
theorem groupStats_196_73_36 : statsWU 196 73 36 = (225663, 26068646, 10615300, 3522176224) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_199_73_36 : statsWU 199 73 36 = (229881, 26903810, 10819873, 3687541508) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_200_73_36 : statsWU 200 73 36 = (231287, 27185010, 10888064, 3743781508) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_201_73_36 : statsWU 201 73 36 = (232693, 27467616, 10956255, 3800585314) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_205_73_36 : statsWU 205 73 36 = (238317, 28612100, 11229019, 4033494838) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_206_73_36 : statsWU 206 73 36 = (239723, 28901736, 11297210, 4093159854) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_207_73_36 : statsWU 207 73 36 = (241129, 29192778, 11365401, 4153405548) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_234_73_36 : statsWU 234 73 36 = (279091, 37582380, 13206558, 6009810618) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_236_73_36 : statsWU 236 73 36 = (281903, 38244606, 13342940, 6165765544) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_237_73_36 : statsWU 237 73 36 = (283309, 38577828, 13411131, 6244739158) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_238_73_36 : statsWU 238 73 36 = (284715, 38912456, 13479322, 6324380622) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_239_73_36 : statsWU 239 73 36 = (286121, 39248490, 13547513, 6404692748) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_240_73_36 : statsWU 240 73 36 = (287527, 39585930, 13615704, 6485678348) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_241_73_36 : statsWU 241 73 36 = (288933, 39924776, 13683895, 6567340234) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_243_73_36 : statsWU 243 73 36 = (291745, 40606686, 13820277, 6732704112) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_244_73_36 : statsWU 244 73 36 = (293151, 40949750, 13888468, 6816411728) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_245_73_36 : statsWU 245 73 36 = (294557, 41294220, 13956659, 6900806878) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_246_73_36 : statsWU 246 73 36 = (295963, 41640096, 14024850, 6985892374) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_247_73_36 : statsWU 247 73 36 = (297369, 41987378, 14093041, 7071671028) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_248_73_36 : statsWU 248 73 36 = (298775, 42336066, 14161232, 7158145652) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_249_73_36 : statsWU 249 73 36 = (300181, 42686160, 14229423, 7245319058) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_250_73_36 : statsWU 250 73 36 = (301587, 43037660, 14297614, 7333194058) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_255_73_36 : statsWU 255 73 36 = (308617, 44816250, 14638569, 7783191388) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_262_73_36 : statsWU 262 73 36 = (318459, 47365328, 15115906, 8443441958) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_263_73_36 : statsWU 263 73 36 = (319865, 47735106, 15184097, 8540693572) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_264_73_36 : statsWU 264 73 36 = (321271, 48106290, 15252288, 8638686148) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_269_73_36 : statsWU 269 73 36 = (328301, 49983300, 15593243, 9139861878) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_274_73_36 : statsWU 274 73 36 = (335331, 51895460, 15934198, 9659983458) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)

def baseRank_74_39 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1443 2922 4436) (quad 7389 10411 13500 18021)) (n (quad 22641 27357 33495 39759) (quad 46145 53940 61885 69975))) (n (n (quad 79458 89112 98931 110124) (quad 121506 133070 145986 159106)) (n (quad 172422 187065 201924 216990) (quad 233355 249945 266750 284823)))) (n (n (n (quad 303127 321651 341409 361401) (quad 381615 403026 424671 446538)) (n (quad 469564 492824 516306 540909) (quad 565746 590805 616947 643323))) (n (n (quad 669921 697564 725441 753540) (quad 782646 811986 841548 872079)) (n (quad 902844 933831 965749 997901) (quad 1030275 1063542 1097043 1130766))))) (n (n (n (n (quad 1165344 1200156 1235190 1271041) (quad 1307126 1343433 1380519 1417839)) (n (quad 1455381 1493664 1532181 1570920) (quad 1610362 1650038 1689936 1730499))) (n (n (quad 1771296 1812315 1853961 1895841) (quad 1937943 1980634 2023559 2066706)) (n (quad 2110404 2154336 2198490 2243157) (quad 2288058 2333181 2378779 2424611)))) (n (n (n (quad 2470665 2517156 2563881 2610828) (quad 2658174 2705754 2753556 2801719)) (n (quad 2850116 2898735 2947677 2996853) (quad 3046251 3095934 3145851 3195990))) (n (n (quad 3246376 3296996 3347838 3398890) (quad 3450140 3501577 3553190 3604968)) (n (quad 3656901 3708979 3761192 3813531) (quad 3865987 3918551 3971215 4023971)))))) (n (n (n (n (n (quad 4076811 4129728 4182715 4235765) (quad 4288872 4342030 4395233 4448476)) (n (quad 4501754 4555062 4608396 4661752) (quad 4715126 4768515 4821916 4875326))) (n (n (quad 4928743 4982165 5035590 5089017) (quad 5142445 5195873 5249301 5302729)) (n (quad 5356157 5409585 5463013 5516441) (quad 5569869 5623297 5676725 5730153)))) (quadraticTree 5 5783581 53428 0)) (quadraticTree 6 7493277 53428 0))) (quadraticTree 8 10912669 53428 0)) (quadraticTree 9 24590237 53428 0))
def tailRank_74_39 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41040)) (n (quad 45146 49550 54264 59301) (quad 64674 70395 76477 82933))) (n (n (quad 89775 97016 104669 112746) (quad 121260 130224 139650 149551)) (n (quad 159940 170829 182231 194159) (quad 206625 219642 233223 247380))))) (n (n (n (n (quad 262126 277474 293436 310025) (quad 327254 345135 363681 382905)) (n (quad 402819 423436 444769 466830) (quad 489632 513188 537510 562611))) (n (n (quad 588504 615201 642715 671059) (quad 700245 730286 761195 792984)) (n (quad 825666 859254 893760 929197) (quad 965578 1002915 1041221 1080509)))) (n (n (n (quad 1120791 1162080 1204389 1247730) (quad 1292116 1337560 1384074 1431671)) (n (quad 1480364 1530165 1581087 1633143) (quad 1686345 1740706 1796239 1852956))) (n (n (quad 1910870 1969994 2030340 2091920) (quad 2154746 2218829 2284180 2350810)) (n (quad 2418729 2487947 2558474 2630319) (quad 2703491 2777999 2853851 2931055)))))) (n (n (n (n (n (quad 3009619 3089550 3170855 3253541) (quad 3337614 3423080 3509945 3598214)) (n (quad 3687892 3778984 3871494 3965426) (quad 4060784 4157571 4255790 4355444))) (n (n (quad 4456535 4559065 4663036 4768449) (quad 4875305 4983605 5093349 5204537)) (n (quad 5317169 5431245 5546765 5663729) (quad 5782137 5901989 6023285 6146025)))) (quadraticTree 5 6270209 125628 1444)) (quadraticTree 6 11006529 171836 1444))) (quadraticTree 8 24915137 264252 1444)) (quadraticTree 9 139695809 633916 1444))
theorem rank_eq_74_39 : buildWUTables 74 39 = (baseRank_74_39, tailRank_74_39) := by
  decide +kernel
private theorem baseStats_74_39 : tailBase 74 39 = (53428, 2764899, 2279829, 155034699) := by decide +kernel
private theorem plateStats_74_39 : tailPlate 74 39 = (1444, 71003) := by decide +kernel
theorem groupStats_225_74_39 : statsWU 225 74 39 = (272916, 35578355, 13072285, 5483215643) :=
  statsWU_of_cached (by decide) baseStats_74_39 plateStats_74_39 (by decide +kernel)
theorem groupStats_249_74_39 : statsWU 249 74 39 = (307572, 43809155, 14776357, 7439691243) :=
  statsWU_of_cached (by decide) baseStats_74_39 plateStats_74_39 (by decide +kernel)
theorem groupStats_265_74_39 : statsWU 265 74 39 = (330676, 49758435, 15912405, 8972121803) :=
  statsWU_of_cached (by decide) baseStats_74_39 plateStats_74_39 (by decide +kernel)
theorem groupStats_266_74_39 : statsWU 266 74 39 = (332120, 50142539, 15983408, 9074293467) :=
  statsWU_of_cached (by decide) baseStats_74_39 plateStats_74_39 (by decide +kernel)
theorem groupStats_267_74_39 : statsWU 267 74 39 = (333564, 50528087, 16054411, 9177234783) :=
  statsWU_of_cached (by decide) baseStats_74_39 plateStats_74_39 (by decide +kernel)

def baseRank_75_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1481 2998 4551) (quad 7581 10680 13848 18486)) (n (quad 23223 28059 34355 40777) (quad 47325 55320 63465 71760))) (n (n (quad 81486 91383 101451 112931) (quad 124600 136458 149706 163158)) (n (quad 176814 191835 207072 222525) (quad 239315 256330 273570 292116)))) (n (n (n (quad 310893 329901 350181 370695) (quad 391443 413426 435643 458095)) (n (quad 481743 505625 529742 555017) (quad 580525 606269 633132 660228))) (n (n (quad 687560 715973 744618 773500) (quad 803424 833580 863973 895370)) (n (quad 926998 958864 991695 1024757) (quad 1058057 1092284 1126741 1161437))))) (n (n (n (n (quad 1197021 1232835 1268888 1305791) (quad 1342923 1380295 1418478 1456890)) (n (quad 1495542 1534967 1574620 1614514) (quad 1655142 1695998 1737095 1778888))) (n (n (quad 1820908 1863170 1906089 1949235) (quad 1992623 2036630 2080863 2125339)) (n (quad 2170395 2215677 2261202 2307269) (quad 2353561 2400097 2447136 2494400)))) (n (n (n (quad 2541908 2589881 2638078 2686520) (quad 2735388 2784480 2833817 2883542)) (n (quad 2933490 2983684 3034227 3084993) (quad 3136005 3187328 3238873 3290665))) (n (n (quad 3342729 3395015 3447548 3500315) (quad 3553304 3606503 3659900 3713484)) (n (quad 3767244 3821169 3875249 3929474) (quad 3983834 4038320 4092923 4147634)))))) (n (n (n (n (n (quad 4202445 4257348 4312335 4367399) (quad 4422533 4477730 4532984 4588289)) (n (quad 4643639 4699029 4754454 4809909) (quad 4865390 4920893 4976414 5031950))) (n (n (quad 5087498 5143055 5198619 5254188) (quad 5309760 5365334 5420909 5476484)) (n (quad 5532059 5587634 5643209 5698784) (quad 5754359 5809934 5865509 5921084)))) (quadraticTree 5 5976659 55575 0)) (quadraticTree 6 7755059 55575 0))) (quadraticTree 8 11311859 55575 0)) (quadraticTree 9 25539059 55575 0))
def tailRank_75_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41040)) (n (quad 45147 49552 54268 59308) (quad 64685 70411 76500 82964))) (n (n (quad 89816 97069 104736 112829) (quad 121362 130347 139797 149725)) (n (quad 160144 171066 182505 194473) (quad 206983 220048 233681 247894))))) (n (n (n (n (quad 262701 278114 294146 310810) (quad 328119 346085 364722 384042)) (n (quad 404058 424783 446230 468411) (quad 491340 515029 539491 564739))) (n (n (quad 590786 617644 645327 673847) (quad 703217 733450 764559 796556)) (n (quad 829455 863268 898008 933688) (quad 970321 1007919 1046496 1086064)))) (n (n (n (quad 1126636 1168225 1210844 1254505) (quad 1299222 1345007 1391873 1439833)) (n (quad 1488900 1539086 1590405 1642869) (quad 1696491 1751284 1807261 1864434))) (n (n (quad 1922817 1982422 2043262 2105350) (quad 2168698 2233318 2299222 2366421)) (n (quad 2434926 2504748 2575897 2648383) (quad 2722216 2797405 2873959 2951887)))))) (n (n (n (n (n (quad 3031197 3111897 3193995 3277498) (quad 3362413 3448747 3536506 3625696)) (n (quad 3716323 3808392 3901908 3996876) (quad 4093300 4191184 4290532 4391347))) (n (n (quad 4493632 4597390 4702623 4809333) (quad 4917522 5027191 5138341 5250973)) (n (quad 5365087 5480683 5597761 5716321) (quad 5836363 5957887 6080893 6205381)))) (quadraticTree 5 6331351 127452 1482)) (quadraticTree 6 11144887 174876 1482))) (quadraticTree 8 25324663 269724 1482)) (quadraticTree 9 142746487 649116 1482))
theorem rank_eq_75_42 : buildWUTables 75 42 = (baseRank_75_42, tailRank_75_42) := by
  decide +kernel
private theorem baseStats_75_42 : tailBase 75 42 = (55575, 2915341, 2403557, 165699209) := by decide +kernel
private theorem plateStats_75_42 : tailPlate 75 42 = (1482, 73853) := by decide +kernel
theorem groupStats_257_75_42 : statsWU 257 75 42 = (326781, 47935537, 15918656, 8395897289) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_258_75_42 : statsWU 258 75 42 = (328263, 48317893, 15992509, 8494545137) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_259_75_42 : statsWU 259 75 42 = (329745, 48701731, 16066362, 8593959179) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_260_75_42 : statsWU 260 75 42 = (331227, 49087051, 16140215, 8694142379) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_261_75_42 : statsWU 261 75 42 = (332709, 49473853, 16214068, 8795097701) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_262_75_42 : statsWU 262 75 42 = (334191, 49862137, 16287921, 8896828109) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_263_75_42 : statsWU 263 75 42 = (335673, 50251903, 16361774, 8999336567) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_264_75_42 : statsWU 264 75 42 = (337155, 50643151, 16435627, 9102626039) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_265_75_42 : statsWU 265 75 42 = (338637, 51035881, 16509480, 9206699489) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_266_75_42 : statsWU 266 75 42 = (340119, 51430093, 16583333, 9311559881) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_267_75_42 : statsWU 267 75 42 = (341601, 51825787, 16657186, 9417210179) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_268_75_42 : statsWU 268 75 42 = (343083, 52222963, 16731039, 9523653347) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_269_75_42 : statsWU 269 75 42 = (344565, 52621621, 16804892, 9630892349) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_270_75_42 : statsWU 270 75 42 = (346047, 53021761, 16878745, 9738930149) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_271_75_42 : statsWU 271 75 42 = (347529, 53423383, 16952598, 9847769711) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_272_75_42 : statsWU 272 75 42 = (349011, 53826487, 17026451, 9957413999) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)

def baseRank_91_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2141 4322 6551) (quad 10909 15352 19881 26531)) (n (quad 33302 40200 49203 58365) (quad 67688 79101 90705 102504))) (n (n (quad 116373 130464 144780 161144) (quad 177758 194624 213513 232677)) (n (quad 252117 273552 295284 317313) (quad 341306 365615 390239 416793)))) (n (n (n (quad 443679 470895 500004 529458) (quad 559254 590903 622907 655262)) (n (quad 689427 723954 758838 795487) (quad 832503 869882 908979 948449))) (n (n (quad 988285 1029794 1071678 1113934) (quad 1157813 1202073 1246705 1292915)) (n (quad 1339505 1386473 1434966 1483845) (quad 1533099 1583833 1634950 1686448))))) (n (n (n (n (quad 1739372 1792685 1846376 1901448) (quad 1956906 2012748 2069917 2127478)) (n (quad 2185420 2244644 2304257 2364257) (quad 2425485 2487108 2549115 2612305))) (n (n (quad 2675887 2739859 2804960 2870459) (quad 2936345 3003315 3070680 3138438)) (n (quad 3207226 3276415 3345994 3416558) (quad 3487520 3558878 3631167 3703860)))) (n (n (n (quad 3776946 3850918 3925291 4000063) (quad 4075667 4151678 4228085 4305279)) (n (quad 4382877 4460877 4539610 4618753) (quad 4698295 4778525 4859162 4940204))) (n (n (quad 5021880 5103969 5186460 5269540) (quad 5353030 5436928 5521361 5606210)) (n (quad 5691464 5777208 5863365 5949933) (quad 6036937 6124360 6212191 6300413)))))) (n (n (n (n (n (quad 6389052 6478054 6567445 6657209) (quad 6747334 6837804 6928646 7019805)) (n (quad 7111308 7203140 7295288 7387737) (quad 7480515 7573566 7666918 7760557))) (n (n (quad 7854469 7948641 8043060 8137713) (quad 8232588 8327673 8422956 8518426)) (n (quad 8614072 8709883 8805849 8901960) (quad 8998206 9094578 9191067 9287664)))) (n (n (n (quad 9384361 9481150 9578023 9674973) (quad 9771993 9869076 9966216 10063407)) (n (quad 10160643 10257919 10355230 10452571) (quad 10549938 10647327 10744734 10842156))) (n (n (quad 10939590 11037033 11134483 11231938) (quad 11329396 11426856 11524317 11621778)) (n (quad 11719239 11816700 11914161 12011622) (quad 12109083 12206544 12304005 12401466))))) (quadraticTree 6 12498927 97461 0))) (quadraticTree 8 18736431 97461 0)) (quadraticTree 9 43686447 97461 0))
def tailRank_91_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64737 70492 76620 83134))) (n (n (quad 90050 97381 105144 113351) (quad 122020 131163 140798 150937)) (n (quad 161599 172795 184545 196860) (quad 209760 223256 237368 252107))))) (n (n (n (n (quad 267493 283537 300259 317670) (quad 335790 354630 374210 394541)) (n (quad 415643 437527 460213 483712) (quad 508044 533220 559260 586175))) (n (n (quad 613985 642701 672343 702922) (quad 734458 766962 800454 834945)) (n (quad 870455 906995 944585 983236) (quad 1022968 1063792 1105728 1148787)))) (n (n (n (quad 1192989 1238345 1284875 1332590) (quad 1381510 1431646 1483018 1535637)) (n (quad 1589523 1644687 1701149 1758920) (quad 1818020 1878460 1940260 2003431))) (n (n (quad 2067993 2133957 2201343 2270162) (quad 2340434 2412170 2485390 2560105)) (n (quad 2636335 2714091 2793393 2874252) (quad 2956688 3040712 3126344 3213595)))))) (n (n (n (n (n (quad 3302484 3393023 3485230 3579117) (quad 3674702 3771997 3871019 3971781)) (n (quad 4074299 4178586 4284658 4392528) (quad 4502211 4613721 4727072 4842278))) (n (n (quad 4959353 5078310 5199162 5321922) (quad 5446602 5573214 5701770 5832281)) (n (quad 5964758 6099212 6235653 6374091) (quad 6514536 6656997 6801483 6948003)))) (n (n (n (quad 7096565 7247177 7399847 7554582) (quad 7711389 7870275 8031246 8194308)) (n (quad 8359467 8526728 8696096 8867576) (quad 9041172 9216888 9394728 9574695))) (n (n (quad 9756792 9941022 10127387 10315889) (quad 10506530 10699311 10894233 11091297)) (n (quad 11290503 11491851 11695341 11900973) (quad 12108747 12318663 12530721 12744921))))) (quadraticTree 6 12961263 218484 2142))) (quadraticTree 8 31262511 355572 2142)) (quadraticTree 9 192203823 903924 2142))
theorem rank_eq_91_41 : buildWUTables 91 41 = (baseRank_91_41, tailRank_91_41) := by
  decide +kernel
private theorem baseStats_91_41 : tailBase 91 41 = (97461, 6213585, 5092115, 429112215) := by decide +kernel
private theorem plateStats_91_41 : tailPlate 91 41 = (2142, 129031) := by decide +kernel
theorem groupStats_255_91_41 : statsWU 255 91 41 = (450891, 67356975, 26382230, 11808733545) :=
  statsWU_of_cached (by decide) baseStats_91_41 plateStats_91_41 (by decide +kernel)

def baseRank_92_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2204 4451 6744) (quad 11234 15810 20473 27325)) (n (quad 34302 41405 50686 60128) (quad 69732 81500 93462 105619))) (n (n (quad 119923 134451 149204 166084) (quad 183215 200598 220085 239847)) (n (quad 259885 282001 304413 327122) (quad 351880 376952 402339 429743)))) (n (n (n (quad 457476 485539 515584 545970) (quad 576698 609370 642392 675765)) (n (quad 711041 746673 782662 820510) (quad 858717 897284 937664 978404))) (n (n (quad 1019507 1062375 1105605 1149198) (quad 1194510 1240182 1286220 1333927)) (n (quad 1381996 1430430 1480487 1530904) (quad 1581689 1634047 1686767 1739854))))) (n (n (n (n (quad 1794468 1849442 1904786 1961607) (quad 2018790 2076342 2135325 2194668)) (n (quad 2254383 2315479 2376937 2438766) (quad 2501930 2565454 2629352 2694535))) (n (n (quad 2760080 2825998 2893155 2960672) (quad 3028565 3097647 3167091 3236910)) (n (quad 3307872 3379194 3450894 3523687) (quad 3596842 3670374 3744953 3819892)))) (n (n (n (quad 3895211 3971527 4048205 4125262) (quad 4203270 4281638 4360388 4440039)) (n (quad 4520052 4600446 4681695 4763304) (quad 4845297 4928095 5011255 5094798))) (n (n (quad 5179100 5263762 5348810 5434567) (quad 5520686 5607190 5694357 5781884)) (n (quad 5869799 5958327 6047217 6136494) (quad 6226338 6316542 6407136 6498247)))))) (n (n (n (n (n (quad 6589720 6681582 6773915 6866608) (quad 6959693 7053199 7147067 7241326)) (n (quad 7335960 7430955 7526295 7622010) (quad 7718040 7814415 7911120 8008140))) (n (n (quad 8105461 8203069 8300950 8399091) (quad 8497479 8596101 8694945 8793999)) (n (quad 8893251 8992690 9092305 9192085) (quad 9292020 9392100 9492315 9592656)))) (n (n (n (quad 9693114 9793680 9894346 9995104) (quad 10095946 10196865 10297854 10398906)) (n (quad 10500015 10601175 10702380 10803625) (quad 10904905 11006215 11107551 11208909))) (n (n (quad 11310285 11411676 11513079 11614491) (quad 11715910 11817334 11918761 12020190)) (n (quad 12121620 12223050 12324480 12425910) (quad 12527340 12628770 12730200 12831630))))) (quadraticTree 6 12933060 101430 0))) (quadraticTree 8 19424580 101430 0)) (quadraticTree 9 45390660 101430 0))
def tailRank_92_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76635 83161))) (n (n (quad 90092 97445 105234 113476) (quad 122185 131379 141071 151279)) (n (quad 162017 173302 185148 197573) (quad 210590 224217 238468 253360))))) (n (n (n (n (quad 268907 285127 302033 319643) (quad 337971 357034 376846 397425)) (n (quad 418784 440941 463910 487708) (quad 512349 537851 564227 591495))) (n (n (quad 619669 648766 678800 709789) (quad 741746 774689 808632 843592)) (n (quad 879583 916623 954725 993907) (quad 1034183 1075570 1118082 1161737)))) (n (n (n (quad 1206548 1252533 1299706 1348084) (quad 1397681 1448515 1500599 1553951)) (n (quad 1608585 1664518 1721764 1780341) (quad 1840262 1901545 1964204 2028256))) (n (n (quad 2093715 2160599 2228921 2298699) (quad 2369947 2442682 2516918 2592673)) (n (quad 2669960 2748797 2829198 2911180) (quad 2994757 3079947 3166763 3255223)))))) (n (n (n (n (n (quad 3345341 3437134 3530616 3625805) (quad 3722714 3821361 3921760 4023928)) (n (quad 4127879 4233630 4341195 4450590) (quad 4561830 4674930 4789905 4906770))) (n (n (quad 5025539 5146226 5268845 5393409) (quad 5519931 5648424 5778900 5911371)) (n (quad 6045849 6182345 6320870 6461435) (quad 6604050 6748725 6895470 7044294)))) (n (n (n (quad 7195206 7348215 7503329 7660556) (quad 7819904 7981380 8144991 8310744)) (n (quad 8478645 8648700 8820915 8995295) (quad 9171845 9350570 9531474 9714561))) (n (n (quad 9899835 10087299 10276956 10468809) (quad 10662860 10859111 11057564 11258220)) (n (quad 11461080 11666145 11873415 12082890) (quad 12294570 12508455 12724545 12942840))))) (quadraticTree 6 13163340 222705 2205))) (quadraticTree 8 31861740 363825 2205)) (quadraticTree 9 196972140 928305 2205))
theorem rank_eq_92_44 : buildWUTables 92 44 = (baseRank_92_44, tailRank_92_44) := by
  decide +kernel
private theorem baseStats_92_44 : tailBase 92 44 = (101430, 6541500, 5386050, 456824550) := by decide +kernel
private theorem plateStats_92_44 : tailPlate 92 44 = (2205, 134760) := by decide +kernel
theorem groupStats_270_92_44 : statsWU 270 92 44 = (496125, 77981295, 29508090, 14441263095) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_271_92_44 : statsWU 271 92 44 = (498330, 78578850, 29642850, 14603200500) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_272_92_44 : statsWU 272 92 44 = (500535, 79178610, 29777610, 14766335220) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_273_92_44 : statsWU 273 92 44 = (502740, 79780575, 29912370, 14930671665) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_274_92_44 : statsWU 274 92 44 = (504945, 80384745, 30047130, 15096214245) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_275_92_44 : statsWU 275 92 44 = (507150, 80991120, 30181890, 15262967370) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_276_92_44 : statsWU 276 92 44 = (509355, 81599700, 30316650, 15430935450) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_282_92_44 : statsWU 282 92 44 = (522585, 85297485, 31125210, 16464504945) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_286_92_44 : statsWU 286 92 44 = (531405, 87806775, 31664250, 17178408975) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_287_92_44 : statsWU 287 92 44 = (533610, 88439610, 31799010, 17360032620) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_294_92_44 : statsWU 294 92 44 = (549045, 92931195, 32742330, 18667145595) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_295_92_44 : statsWU 295 92 44 = (551250, 93581670, 32877090, 18859035720) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_296_92_44 : statsWU 296 92 44 = (553455, 94234350, 33011850, 19052229000) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_297_92_44 : statsWU 297 92 44 = (555660, 94889235, 33146610, 19246729845) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_346_92_44 : statsWU 346 92 44 = (663705, 129679725, 39749850, 30470876625) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)

def baseRank_112_55 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3247 6548 9904) (quad 16502 23206 30017 40062)) (n (quad 50262 60618 74197 87977) (quad 101959 119150 136585 154265))) (n (n (quad 175137 196293 217734 242347) (quad 267281 292537 320942 349702)) (n (quad 378818 411057 443682 476694) (quad 512800 549320 586255 626252)))) (n (n (n (quad 666688 707564 751467 795831) (quad 840657 888472 936767 985543)) (n (quad 1037267 1089487 1142204 1197825) (quad 1253955 1310595 1370092 1430108))) (n (n (quad 1490644 1553987 1617856 1682252) (quad 1749402 1817082 1885293 1956202)) (n (quad 2027642 2099615 2174228 2249373) (quad 2325051 2403312 2482104 2561431))))) (n (n (n (n (quad 2643282 2725665 2808583 2893968) (quad 2979884 3066337 3155198 3244591)) (n (quad 3334521 3426802 3519614 3612965) (quad 3708608 3804783 3901497 4000446))) (n (n (quad 4099926 4199947 4302144 4404873) (quad 4508143 4613532 4719452 4825915)) (n (quad 4934438 5043493 5153091 5264692) (quad 5376824 5489501 5604122 5719275)))) (n (n (n (quad 5834973 5952558 6070674 6189337) (quad 6309828 6430851 6552421 6675762)) (n (quad 6799634 6924055 7050188 7176853) (quad 7304067 7432936 7562336 7692287))) (n (n (quad 7823834 7955913 8088543 8222712) (quad 8357412 8492665 8629398 8766663)) (n (quad 8904481 9043722 9183494 9323821) (quad 9465512 9607735 9750513 9894598)))))) (n (n (n (n (n (quad 10039214 10184387 10330808 10477761) (quad 10625271 10773972 10923204 11072995)) (n (quad 11223918 11375373 11527387 11680476) (quad 11834096 11988277 12143474 12299203))) (n (n (quad 12455493 12612742 12770522 12928865) (quad 13088108 13247883 13408221 13569402)) (n (quad 13731114 13893391 14056452 14220045) (quad 14384203 14549088 14714504 14880487)))) (n (n (n (quad 15047138 15214321 15382071 15550432) (quad 15719324 15888785 16058798 16229343)) (n (quad 16400457 16572066 16744207 16916861) (quad 17090010 17263636 17437721 17612248))) (n (n (quad 17787200 17962560 18138312 18314440) (quad 18490928 18667761 18844924 19022402)) (n (quad 19200181 19378247 19556586 19735185) (quad 19914031 20093111 20272413 20451925))))) (n (n (n (n (quad 20631635 20811532 20991605 21171843) (quad 21352236 21532774 21713447 21894246)) (n (quad 22075162 22256186 22437310 22618526) (quad 22799826 22981203 23162650 23344160))) (n (n (quad 23525727 23707345 23889008 24070711) (quad 24252449 24434217 24616011 24797827)) (n (quad 24979661 25161510 25343371 25525241) (quad 25707118 25889000 26070885 26252772)))) (quadraticTree 5 26434660 181888 0)))) (quadraticTree 8 32255076 181888 0)) (quadraticTree 9 78818404 181888 0))
def tailRank_112_55 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173754 185742 198337) (quad 211559 225426 239958 255173))))) (n (n (n (n (quad 271091 287730 305110 323249) (quad 342167 361882 382414 403781)) (n (quad 426003 449098 473086 497985) (quad 523815 550594 578342 607077))) (n (n (quad 636819 667586 699398 732273) (quad 766231 801290 837470 874789)) (n (quad 913267 952922 993774 1035841) (quad 1079143 1123698 1169526 1216645)))) (n (n (n (quad 1265075 1314834 1365942 1418417) (quad 1472279 1527546 1584238 1642373)) (n (quad 1701971 1763050 1825630 1889729) (quad 1955367 2022562 2091334 2161701))) (n (n (quad 2233683 2307298 2382566 2459505) (quad 2538135 2618474 2700542 2784357)) (n (quad 2869939 2957306 3046478 3137473) (quad 3230311 3325010 3421590 3520069)))))) (n (n (n (n (n (quad 3620467 3722802 3827094 3933361) (quad 4041623 4151898 4264206 4378565)) (n (quad 4494995 4613514 4734142 4856897) (quad 4981799 5108866 5238118 5369573))) (n (n (quad 5503251 5639170 5777350 5917809) (quad 6060567 6205642 6353054 6502821)) (n (quad 6654963 6809498 6966446 7125825) (quad 7287655 7451954 7618742 7788037)))) (n (n (n (quad 7959859 8134226 8311158 8490673) (quad 8672791 8857530 9044910 9234949)) (n (quad 9427667 9623082 9821213 10022079) (quad 10225698 10432088 10641267 10853252))) (n (n (quad 11068060 11285708 11506212 11729588) (quad 11955852 12185019 12417104 12652122)) (n (quad 12890087 13131013 13374914 13621803) (quad 13871693 14124597 14380527 14639495))))) (n (n (n (n (quad 14901513 15166592 15434743 15705977) (quad 15980304 16257734 16538277 16821942)) (n (quad 17108738 17398674 17691758 17987998) (quad 18287402 18589977 18895730 19204668))) (n (n (quad 19516797 19832123 20150652 20472389) (quad 20797339 21125507 21456897 21791513)) (n (quad 22129359 22470438 22814753 23162307) (quad 23513102 23867140 24224423 24584952)))) (quadraticTree 5 24948728 367024 3248)))) (quadraticTree 8 38304504 470960 3248)) (quadraticTree 9 264884984 1302448 3248))
theorem rank_eq_112_55 : buildWUTables 112 55 = (baseRank_112_55, tailRank_112_55) := by
  decide +kernel
private theorem baseStats_112_55 : tailBase 112 55 = (181888, 14308252, 11790296, 1218073892) := by decide +kernel
private theorem plateStats_112_55 : tailPlate 112 55 = (3248, 241948) := by decide +kernel
theorem groupStats_368_112_55 : statsWU 368 112 55 = (1016624, 214644892, 73970932, 53893254436) :=
  statsWU_of_cached (by decide) baseStats_112_55 plateStats_112_55 (by decide +kernel)

end Koala7000.Anchor25QCert
