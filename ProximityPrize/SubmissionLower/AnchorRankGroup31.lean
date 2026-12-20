import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_59_26 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 917 1859 2832) (quad 4712 6645 8632 11518)) (n (quad 14478 17516 21439 25457) (quad 29572 34557 39654 44865))) (n (n (quad 50928 57117 63434 70582) (quad 77867 85291 93522 101898)) (n (quad 110421 119724 129177 138782) (quad 149138 159647 170313 181699)))) (n (n (n (quad 193242 204944 217337 229887) (quad 242601 255972 269504 283199)) (n (quad 297522 312003 326652 341893) (quad 357296 372865 388997 405288))) (n (n (quad 421750 438739 455891 473212) (quad 491031 509010 527163 545778)) (n (quad 564557 583508 602892 622437) (quad 642159 662278 682562 703021))))) (n (n (n (n (quad 723848 744837 766006 787507) (quad 809174 831019 853167 875478)) (n (quad 897972 920733 943661 966770) (quad 990117 1013628 1037325 1061224))) (n (n (quad 1085291 1109542 1133966 1158556) (quad 1183301 1208218 1233272 1258480)) (n (quad 1283832 1309320 1334934 1360692) (quad 1386558 1412550 1438659 1464876)))) (n (n (n (quad 1491193 1517602 1544095 1570665) (quad 1597305 1624008 1650768 1677579)) (n (quad 1704435 1731331 1758262 1785223) (quad 1812210 1839219 1866246 1893288))) (n (n (quad 1920342 1947405 1974475 2001550) (quad 2028628 2055708 2082789 2109870)) (n (quad 2136951 2164032 2191113 2218194) (quad 2245275 2272356 2299437 2326518)))))) (quadraticTree 7 2353599 27081 0)) (quadraticTree 8 5819967 27081 0)) (quadraticTree 9 12752703 27081 0))
def tailRank_59_26 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11934 13582 15392 17375)))) (n (n (n (quad 19539 21895 24451 27219) (quad 30206 33425 36883 40593)) (n (quad 44562 48804 53325 58139) (quad 63253 68680 74427 80508))) (n (n (quad 86929 93704 100840 108350) (quad 116241 124527 133214 142316)) (n (quad 151840 161799 172200 183057) (quad 194376 206171 218449 231223))))) (n (n (n (n (quad 244500 258294 272611 287465) (quad 302863 318818 335337 352434)) (n (quad 370115 388394 407278 426780) (quad 446907 467673 489084 511154))) (n (n (quad 533890 557305 581406 606206) (quad 631712 657936 684886 712573)) (n (quad 741005 770193 800145 830871) (quad 862380 894681 927783 961695)))) (n (n (n (quad 996425 1031981 1068371 1105602) (quad 1143681 1182615 1222410 1263072)) (n (quad 1304607 1347020 1390316 1434500) (quad 1479576 1525548 1572420 1620195))) (n (n (quad 1668876 1718466 1768967 1820381) (quad 1872710 1925955 1980117 2035197)) (n (quad 2091195 2148111 2205945 2264697) (quad 2324367 2384955 2446461 2508885)))))) (quadraticTree 7 2572227 64260 918)) (quadraticTree 8 18259011 181764 918)) (quadraticTree 9 94754115 416772 918))
theorem rank_eq_59_26 : buildWUTables 59 26 = (baseRank_59_26, tailRank_59_26) := by decide +kernel
private theorem baseStats_59_26 : tailBase 59 26 = (27081, 1112769, 910251, 49618971) := by decide +kernel
private theorem plateStats_59_26 : tailPlate 59 26 = (918, 35739) := by decide +kernel
theorem groupStats_164_59_26 : statsWU 164 59 26 = (124389, 11962611, 4698585, 1350480969) :=
  statsWU_of_cached (by decide) baseStats_59_26 plateStats_59_26 (by decide +kernel)
theorem groupStats_210_59_26 : statsWU 210 59 26 = (166617, 19880361, 6342579, 2842501779) :=
  statsWU_of_cached (by decide) baseStats_59_26 plateStats_59_26 (by decide +kernel)

def baseRank_79_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1633 3302 5011) (quad 8345 11752 15233 20331)) (n (quad 25534 30844 37759 44809) (quad 51996 60773 69712 78815))) (n (n (quad 89490 100351 111400 124000) (quad 136807 149823 164366 179134)) (n (quad 194129 210624 227359 244336) (quad 262783 281482 300435 320825)))) (n (n (n (quad 341476 362390 384705 407287) (quad 430138 454351 478834 503590)) (n (quad 529667 556017 582642 610548) (quad 638727 667185 696880 726851))) (n (n (quad 757100 788546 820266 852268) (quad 885422 918853 952565 987389)) (n (quad 1022488 1057872 1094323 1131052) (quad 1168065 1206105 1244421 1283025))))) (n (n (n (n (quad 1322611 1362476 1402628 1443722) (quad 1485093 1526755 1569314 1612153)) (n (quad 1655282 1699268 1743532 1788090) (quad 1833460 1879111 1925055 1971771))) (n (n (quad 2018766 2066058 2114077 2162378) (quad 2210975 2260259 2309823 2359687)) (n (quad 2410193 2460982 2512070 2563760) (quad 2615731 2668005 2720836 2773951)))) (n (n (n (quad 2827368 2881302 2935518 2990040) (quad 3045034 3100313 3155897 3211913)) (n (quad 3268212 3324820 3381815 3439096) (quad 3496685 3554621 3612841 3671373))) (n (n (quad 3730207 3789328 3848760 3908454) (quad 3968434 4028686 4089199 4149959)) (n (quad 4210991 4272245 4333746 4395481) (quad 4457438 4519605 4581970 4644522)))))) (n (n (n (n (n (quad 4707250 4770143 4833191 4896384) (quad 4959712 5023166 5086737 5150416)) (n (quad 5214195 5278066 5342021 5406053) (quad 5470155 5534320 5598542 5662815))) (n (n (quad 5727133 5791491 5855884 5920307) (quad 5984756 6049227 6113716 6178220)) (n (quad 6242736 6307261 6371793 6436330) (quad 6500870 6565412 6629955 6694498)))) (quadraticTree 5 6759041 64543 0)) (quadraticTree 6 8824417 64543 0))) (quadraticTree 8 12955169 64543 0)) (quadraticTree 9 29478177 64543 0))
def tailRank_79_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41040)) (n (quad 45147 49552 54269 59310) (quad 64690 70420 76516 82989))) (n (n (quad 89855 97125 104815 112936) (quad 121504 130530 140030 150015)) (n (quad 160501 171499 183025 195090) (quad 207710 220896 234664 249025))))) (n (n (n (n (quad 263995 279585 295811 312684) (quad 330220 348430 367330 386931)) (n (quad 407249 428295 450085 472630) (quad 495946 520044 544940 570645))) (n (n (quad 597175 624541 652759 681840) (quad 711800 742650 774406 807079)) (n (quad 840685 875235 910745 947226) (quad 984694 1023160 1062640 1103145)))) (n (n (n (quad 1144691 1187289 1230955 1275700) (quad 1321540 1368486 1416554 1465755)) (n (quad 1516105 1567615 1620301 1674174) (quad 1729250 1785540 1843060 1901821))) (n (n (quad 1961839 2023125 2085695 2149560) (quad 2214735 2281232 2349065 2418246)) (n (quad 2488789 2560706 2634010 2708714) (quad 2784830 2862370 2941346 3021769)))))) (n (n (n (n (n (quad 3103650 3187000 3271829 3358147) (quad 3445964 3535289 3626131 3718499)) (n (quad 3812401 3907845 4004839 4103390) (quad 4203505 4305191 4408454 4513300))) (n (n (quad 4619735 4727764 4837392 4948624) (quad 5061464 5175916 5291984 5409671)) (n (quad 5528980 5649914 5772475 5896665) (quad 6022486 6149939 6279025 6409745)))) (quadraticTree 5 6542099 133988 1634)) (quadraticTree 6 11640179 186276 1634))) (quadraticTree 8 26855987 290852 1634)) (quadraticTree 9 154647859 709156 1634))
theorem rank_eq_79_37 : buildWUTables 79 37 = (baseRank_79_37, tailRank_79_37) := by decide +kernel
private theorem baseStats_79_37 : tailBase 79 37 = (64543, 3567839, 2934379, 213683899) := by decide +kernel
private theorem plateStats_79_37 : tailPlate 79 37 = (1634, 85633) := by decide +kernel
theorem groupStats_211_79_37 : statsWU 211 79 37 = (281865, 35079529, 14323568, 5103211577) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_212_79_37 : statsWU 212 79 37 = (283499, 35425937, 14409201, 5176650073) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_214_79_37 : statsWU 214 79 37 = (286767, 36123655, 14580467, 5325613683) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_272_79_37 : statsWU 272 79 37 = (381539, 59200637, 19547181, 10971418653) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_273_79_37 : statsWU 273 79 37 = (383173, 59646719, 19632814, 11093199039) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_274_79_37 : statsWU 274 79 37 = (384807, 60094435, 19718447, 11215873223) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_275_79_37 : statsWU 275 79 37 = (386441, 60543785, 19804080, 11339444473) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_276_79_37 : statsWU 276 79 37 = (388075, 60994769, 19889713, 11463916057) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_277_79_37 : statsWU 277 79 37 = (389709, 61447387, 19975346, 11589291243) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_278_79_37 : statsWU 278 79 37 = (391343, 61901639, 20060979, 11715573299) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_279_79_37 : statsWU 279 79 37 = (392977, 62357525, 20146612, 11842765493) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_280_79_37 : statsWU 280 79 37 = (394611, 62815045, 20232245, 11970871093) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_281_79_37 : statsWU 281 79 37 = (396245, 63274199, 20317878, 12099893367) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_282_79_37 : statsWU 282 79 37 = (397879, 63734987, 20403511, 12229835583) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)

def baseRank_80_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1680 3399 5156) (quad 8589 12097 15678 20928)) (n (quad 26286 31749 38871 46131) (quad 53525 62565 71770 81135))) (n (n (quad 92130 103314 114681 127659) (quad 140847 154238 169218 184426)) (n (quad 199854 216846 234081 251550) (quad 270555 289815 309320 330330)))) (n (n (n (quad 351604 373131 396129 419397) (quad 442923 467883 493116 518609)) (n (quad 545496 572656 600076 628849) (quad 657895 687201 717819 748710))) (n (n (quad 779861 812283 844978 877933) (quad 912118 946576 981294 1017201)) (n (quad 1053381 1089821 1127409 1165270) (quad 1203391 1242619 1282120 1321881))))) (n (n (n (n (quad 1362708 1403808 1445168 1487553) (quad 1530211 1573129 1617031 1661206)) (n (quad 1705641 1751019 1796670 1842581) (quad 1889394 1936480 1983826 2032033))) (n (n (quad 2080513 2129253 2178813 2228646) (quad 2278739 2329611 2380756 2432161)) (n (quad 2484304 2536720 2589396 2642769) (quad 2696415 2750321 2804883 2859718)))) (n (n (n (quad 2914813 2970523 3026506 3082749) (quad 3139566 3196656 3254006 3311889)) (n (quad 3370045 3428461 3487369 3546550) (quad 3605991 3665883 3726048 3786473))) (n (n (quad 3847308 3908416 3969784 4031521) (quad 4093531 4155801 4218399 4281270)) (n (quad 4344401 4407819 4471510 4535461) (quad 4599659 4664091 4728745 4793609)))))) (n (n (n (n (n (quad 4858671 4923920 4989345 5054935) (quad 5120680 5186570 5252595 5318746)) (n (quad 5385014 5451390 5517866 5584434) (quad 5651086 5717815 5784614 5851476))) (n (n (quad 5918395 5985365 6052380 6119435) (quad 6186525 6253645 6320791 6387959)) (n (quad 6455145 6522346 6589559 6656781) (quad 6724010 6791244 6858481 6925720)))) (quadraticTree 5 6992960 67240 0)) (quadraticTree 6 9144640 67240 0))) (quadraticTree 8 13448000 67240 0)) (quadraticTree 9 30661440 67240 0))
def tailRank_80_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54284 59336) (quad 64730 70479 76597 83098))) (n (n (quad 89995 97302 105033 113201) (quad 121820 130904 140466 150520)) (n (quad 161080 172159 183771 195930) (quad 208649 221942 235823 250305))))) (n (n (n (n (quad 265402 281128 297496 314520) (quad 332214 350591 369665 389450)) (n (quad 409959 431206 453205 475969) (quad 499512 523848 548990 574952))) (n (n (quad 601748 629391 657895 687274) (quad 717541 748710 780795 813809)) (n (quad 847766 882680 918564 955432) (quad 993298 1032175 1072077 1113018)))) (n (n (n (quad 1155011 1198070 1242209 1287441) (quad 1333780 1381240 1429834 1479576)) (n (quad 1530480 1582559 1635827 1690298) (quad 1745985 1802902 1861063 1920481))) (n (n (quad 1981170 2043144 2106416 2171000) (quad 2236910 2304159 2372761 2442730)) (n (quad 2514079 2586822 2660973 2736545) (quad 2813551 2892004 2971916 3053299)))))) (n (n (n (n (n (quad 3136165 3220525 3306390 3393771) (quad 3482678 3573121 3665110 3758654)) (n (quad 3853762 3950443 4048705 4148556) (quad 4250004 4353056 4457719 4564000))) (n (n (quad 4671905 4781440 4892611 5005423) (quad 5119881 5235990 5353754 5473177)) (n (quad 5594263 5717015 5841436 5967529) (quad 6095296 6224739 6355860 6488660)))) (quadraticTree 5 6623140 136161 1681)) (quadraticTree 6 11814068 189953 1681))) (quadraticTree 8 27359956 297537 1681)) (quadraticTree 9 158397268 727873 1681))
theorem rank_eq_80_40 : buildWUTables 80 40 = (baseRank_80_40, tailRank_80_40) := by decide +kernel
private theorem baseStats_80_40 : tailBase 80 40 = (67240, 3765440, 3104520, 228414280) := by decide +kernel
private theorem plateStats_80_40 : tailPlate 80 40 = (1681, 89380) := by decide +kernel
theorem groupStats_241_80_40 : statsWU 241 80 40 = (339562, 47473121, 17584080, 7839042601) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_242_80_40 : statsWU 242 80 40 = (341243, 47879923, 17673460, 7937488685) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_246_80_40 : statsWU 246 80 40 = (347967, 49523941, 18030980, 8339459491) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_247_80_40 : statsWU 247 80 40 = (349648, 49939148, 18120360, 8442015620) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_248_80_40 : statsWU 248 80 40 = (351329, 50356036, 18209740, 8545403844) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_249_80_40 : statsWU 249 80 40 = (353010, 50774605, 18299120, 8649627525) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_250_80_40 : statsWU 250 80 40 = (354691, 51194855, 18388500, 8754690025) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_251_80_40 : statsWU 251 80 40 = (356372, 51616786, 18477880, 8860594706) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_252_80_40 : statsWU 252 80 40 = (358053, 52040398, 18567260, 8967344930) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_253_80_40 : statsWU 253 80 40 = (359734, 52465691, 18656640, 9074944059) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_257_80_40 : statsWU 257 80 40 = (366458, 54183673, 19014160, 9513896865) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_258_80_40 : statsWU 258 80 40 = (368139, 54617371, 19103540, 9625790949) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_259_80_40 : statsWU 259 80 40 = (369820, 55052750, 19192920, 9738554110) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_260_80_40 : statsWU 260 80 40 = (371501, 55489810, 19282300, 9852189710) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_261_80_40 : statsWU 261 80 40 = (373182, 55928551, 19371680, 9966701111) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_262_80_40 : statsWU 262 80 40 = (374863, 56368973, 19461060, 10082091675) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_263_80_40 : statsWU 263 80 40 = (376544, 56811076, 19550440, 10198364764) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_264_80_40 : statsWU 264 80 40 = (378225, 57254860, 19639820, 10315523740) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_265_80_40 : statsWU 265 80 40 = (379906, 57700325, 19729200, 10433571965) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_266_80_40 : statsWU 266 80 40 = (381587, 58147471, 19818580, 10552512801) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_267_80_40 : statsWU 267 80 40 = (383268, 58596298, 19907960, 10672349610) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_268_80_40 : statsWU 268 80 40 = (384949, 59046806, 19997340, 10793085754) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_269_80_40 : statsWU 269 80 40 = (386630, 59498995, 20086720, 10914724595) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_270_80_40 : statsWU 270 80 40 = (388311, 59952865, 20176100, 11037269495) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_271_80_40 : statsWU 271 80 40 = (389992, 60408416, 20265480, 11160723816) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_272_80_40 : statsWU 272 80 40 = (391673, 60865648, 20354860, 11285090920) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_273_80_40 : statsWU 273 80 40 = (393354, 61324561, 20444240, 11410374169) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_274_80_40 : statsWU 274 80 40 = (395035, 61785155, 20533620, 11536576925) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_275_80_40 : statsWU 275 80 40 = (396716, 62247430, 20623000, 11663702550) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_276_80_40 : statsWU 276 80 40 = (398397, 62711386, 20712380, 11791754406) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_277_80_40 : statsWU 277 80 40 = (400078, 63177023, 20801760, 11920735855) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_278_80_40 : statsWU 278 80 40 = (401759, 63644341, 20891140, 12050650259) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_279_80_40 : statsWU 279 80 40 = (403440, 64113340, 20980520, 12181500980) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_280_80_40 : statsWU 280 80 40 = (405121, 64584020, 21069900, 12313291380) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_283_80_40 : statsWU 283 80 40 = (410164, 66006146, 21338040, 12714334274) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_284_80_40 : statsWU 284 80 40 = (411845, 66483550, 21427420, 12849917010) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_289_80_40 : statsWU 289 80 40 = (420250, 68895785, 21874320, 13542245265) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_290_80_40 : statsWU 290 80 40 = (421931, 69383275, 21963700, 13683617365) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_301_80_40 : statsWU 301 80 40 = (440422, 74856611, 22946880, 15303909731) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)

end Koala7000.Anchor25QCert
