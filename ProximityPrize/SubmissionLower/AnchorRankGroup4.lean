import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_62_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1019 2066 3144) (quad 5234 7380 9583 12790)) (n (quad 16077 19445 23806 28268) (quad 32832 38375 44037 49819))) (n (n (quad 56563 63441 70454 78409) (quad 86510 94758 103925 113247)) (n (quad 122725 133096 143628 154322) (quad 165880 177602 189489 202209)))) (n (n (n (quad 215094 228147 242000 256020) (quad 270208 285165 300287 315580)) (n (quad 331607 347801 364165 381232) (quad 398464 415869 433942 452182))) (n (n (quad 470594 489643 508857 528246) (quad 548237 568395 588727 609630)) (n (quad 630698 651943 673724 695672) (quad 717796 740425 763219 786192))))) (n (n (n (n (quad 809635 833245 857033 881260) (quad 905652 930225 955202 980346)) (n (quad 1005670 1031367 1057229 1083274) (quad 1109657 1136207 1162939 1189978))) (n (n (quad 1217182 1244571 1272232 1300060) (quad 1328072 1356325 1384743 1413348)) (n (quad 1442159 1471137 1500301 1529640) (quad 1559145 1588805 1618640 1648610)))) (n (n (n (quad 1678735 1709005 1739410 1769941) (quad 1800589 1831345 1862201 1893149)) (n (quad 1924181 1955290 1986469 2017711) (quad 2049010 2080360 2111755 2143190))) (n (n (quad 2174660 2206160 2237686 2269234) (quad 2300800 2332381 2363974 2395576)) (n (quad 2427185 2458799 2490416 2522035) (quad 2553655 2585275 2616895 2648515)))))) (quadraticTree 7 2680135 31620 0)) (quadraticTree 8 6727495 31620 0)) (quadraticTree 9 14822215 31620 0))
def tailRank_62_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17390)))) (n (n (n (quad 19566 21937 24515 27309) (quad 30331 33590 37099 40866)) (n (quad 44904 49222 53832 58743) (quad 63968 69515 75397 81623))) (n (n (quad 88205 95152 102477 110188) (quad 118298 126816 135754 145121)) (n (quad 154930 165189 175911 187105) (quad 198783 210954 223631 236822))))) (n (n (n (n (quad 250540 264794 279596 294955) (quad 310884 327391 344489 362187)) (n (quad 380497 399428 418993 439200) (quad 460062 481588 503790 526677))) (n (n (quad 550262 574553 599563 625301) (quad 651779 679006 706995 735754)) (n (quad 765296 795630 826768 858719) (quad 891495 925105 959560 994870)))) (n (n (n (quad 1031045 1068095 1106030 1144859) (quad 1184591 1225235 1266799 1309291)) (n (quad 1352719 1397090 1442411 1488689) (quad 1535930 1584140 1633325 1683490))) (n (n (quad 1734640 1786780 1839914 1894046) (quad 1949180 2005319 2062466 2120624)) (n (quad 2179795 2239981 2301184 2363405) (quad 2426645 2490905 2556185 2622485)))))) (quadraticTree 7 2689805 68340 1020)) (quadraticTree 8 19727885 198900 1020)) (quadraticTree 9 103939085 460020 1020))
theorem rank_eq_62_29 : buildWUTables 62 29 = (baseRank_62_29, tailRank_62_29) := by decide +kernel
private theorem baseStats_62_29 : tailBase 62 29 = (31620, 1367225, 1124775, 64112525) := by decide +kernel
private theorem plateStats_62_29 : tailPlate 62 29 = (1020, 41915) := by decide +kernel
theorem groupStats_181_62_29 : statsWU 181 62 29 = (154020, 16238825, 6154575, 2017881725) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem groupStats_182_62_29 : statsWU 182 62 29 = (155040, 16424465, 6196490, 2051668205) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem groupStats_183_62_29 : statsWU 183 62 29 = (156060, 16611125, 6238405, 2085826985) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem groupStats_184_62_29 : statsWU 184 62 29 = (157080, 16798805, 6280320, 2120360105) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)

def baseRank_63_32 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1055 2140 3255) (quad 5421 7644 9924 13248)) (n (quad 16653 20139 24659 29281) (quad 34005 39750 45615 51600))) (n (n (quad 58590 65715 72975 81221) (quad 89614 98154 107658 117318)) (n (quad 127134 137889 148806 159885) (quad 171875 184030 196350 209550)))) (n (n (n (quad 222915 236446 250824 265367) (quad 280076 295600 311288 327143)) (n (quad 343780 360581 377549 395267) (quad 413148 431197 449963 468892))) (n (n (quad 487989 507771 527715 547828) (quad 568593 589520 610616 632332)) (n (quad 654209 676256 698890 721685) (quad 744650 768170 791850 815701))))) (n (n (n (n (quad 840074 864607 889311 914505) (quad 939858 965383 991365 1017506)) (n (quad 1043819 1070557 1097453 1124522) (quad 1151983 1179602 1207394 1235546))) (n (n (quad 1263855 1292338 1321148 1350115) (quad 1379256 1408692 1438284 1468051)) (n (quad 1498080 1528265 1558625 1589215) (quad 1619960 1650881 1681999 1713272)))) (n (n (n (quad 1744721 1776335 1808104 1840018) (quad 1872067 1904242 1936534 1968934)) (n (quad 2001434 2034026 2066702 2099455) (quad 2132278 2165164 2198107 2231101))) (n (n (quad 2264140 2297219 2330333 2363477) (quad 2396647 2429839 2463049 2496274)) (n (quad 2529511 2562757 2596010 2629268) (quad 2662529 2695792 2729056 2762320)))))) (quadraticTree 7 2795584 33264 0)) (quadraticTree 8 7053376 33264 0)) (quadraticTree 9 15568960 33264 0))
def tailRank_63_32 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21944 24528 27331) (quad 30364 33638 37164 40952)) (n (quad 45014 49360 54001 58948) (quad 64212 69803 75733 82012))) (n (n (quad 88651 95661 103053 110837) (quad 119025 127627 136654 146117)) (n (quad 156027 166394 177230 188545) (quad 200350 212656 225474 238814))))) (n (n (n (n (quad 252688 267106 282079 297618) (quad 313734 330437 347739 365650)) (n (quad 384181 403343 423147 443603) (quad 464723 486517 508996 532171))) (n (n (quad 556053 580652 605980 632047) (quad 658864 686442 714792 743924)) (n (quad 773850 804580 836125 868496) (quad 901704 935759 970673 1006456)))) (n (n (n (quad 1043119 1080673 1119128 1158494) (quad 1198781 1239998 1282154 1325258)) (n (quad 1369318 1414342 1460338 1507313) (quad 1555274 1604228 1654181 1705139))) (n (n (quad 1757108 1810093 1864099 1919131) (quad 1975193 2032289 2090423 2149598)) (n (quad 2209817 2271083 2333398 2396764) (quad 2461183 2526656 2593184 2660768)))))) (quadraticTree 7 2729408 69696 1056)) (quadraticTree 8 20233664 204864 1056)) (quadraticTree 9 107146688 475200 1056))
theorem rank_eq_63_32 : buildWUTables 63 32 = (baseRank_63_32, tailRank_63_32) := by decide +kernel
private theorem baseStats_63_32 : tailBase 63 32 = (33264, 1462208, 1205776, 69689488) := by decide +kernel
private theorem plateStats_63_32 : tailPlate 63 32 = (1056, 44176) := by decide +kernel
theorem groupStats_230_63_32 : statsWU 230 63 32 = (210672, 27452480, 8627344, 4294513168) :=
  statsWU_of_cached (by decide) baseStats_63_32 plateStats_63_32 (by decide +kernel)
theorem groupStats_231_63_32 : statsWU 231 63 32 = (211728, 27696416, 8671520, 4350862384) :=
  statsWU_of_cached (by decide) baseStats_63_32 plateStats_63_32 (by decide +kernel)
theorem groupStats_232_63_32 : statsWU 232 63 32 = (212784, 27941408, 8715696, 4407700528) :=
  statsWU_of_cached (by decide) baseStats_63_32 plateStats_63_32 (by decide +kernel)
theorem groupStats_236_63_32 : statsWU 236 63 32 = (217008, 28931936, 8892400, 4639984624) :=
  statsWU_of_cached (by decide) baseStats_63_32 plateStats_63_32 (by decide +kernel)
theorem groupStats_237_63_32 : statsWU 237 63 32 = (218064, 29182208, 8936576, 4699299088) :=
  statsWU_of_cached (by decide) baseStats_63_32 plateStats_63_32 (by decide +kernel)

def baseRank_64_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1088 2207 3356) (quad 5589 7881 10230 13656)) (n (quad 17166 20757 25415 30179) (quad 35045 40965 47010 53175))) (n (n (quad 60378 67722 75201 83699) (quad 92351 101150 110946 120906)) (n (quad 131022 142110 153369 164790) (quad 177155 189695 202400 216018)))) (n (n (n (quad 229812 243771 258610 273625) (quad 288805 304832 321035 337403)) (n (quad 354585 371943 389466 407770) (quad 426250 444895 464288 483857))) (n (n (quad 503591 524040 544665 565455) (quad 586927 608575 630388 652850)) (n (quad 675488 698291 721710 745305) (quad 769065 793408 817927 842611))))) (n (n (n (n (quad 867845 893255 918830 944922) (quad 971190 997623 1024540 1051633)) (n (quad 1078891 1106600 1134485 1162535) (quad 1191003 1219647 1248456 1277650))) (n (n (quad 1307020 1336555 1366442 1396505) (quad 1426733 1457280 1488003 1518891)) (n (quad 1550065 1581415 1612930 1644698) (quad 1676642 1708751 1741080 1773585)))) (n (n (n (quad 1806255 1839112 1872145 1905343) (quad 1938696 1972194 2005827 2039586)) (n (quad 2073462 2107446 2141530 2175706) (quad 2209966 2244303 2278710 2313180))) (n (n (quad 2347707 2382285 2416908 2451571) (quad 2486269 2520997 2555751 2590527)) (n (quad 2625321 2660130 2694951 2729781) (quad 2764618 2799460 2834305 2869152)))))) (quadraticTree 7 2904000 34848 0)) (quadraticTree 8 7364544 34848 0)) (quadraticTree 9 16285632 34848 0))
def tailRank_64_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24530 27335) (quad 30371 33649 37180 40975)) (n (quad 45045 49401 54054 59015) (quad 64295 69905 75856 82159))) (n (n (quad 88825 95865 103290 111111) (quad 119339 127985 137060 146575)) (n (quad 156541 166969 177870 189255) (quad 201135 213521 226424 239855))))) (n (n (n (n (quad 253825 268345 283426 299079) (quad 315315 332145 349580 367631)) (n (quad 386309 405625 425590 446215) (quad 467511 489489 512160 535535))) (n (n (quad 559625 584441 609994 636295) (quad 663355 691185 719796 749199)) (n (quad 779405 810425 842270 874951) (quad 908479 942865 978120 1014255)))) (n (n (n (quad 1051281 1089209 1128050 1167815) (quad 1208514 1250157 1292754 1336314)) (n (quad 1380846 1426359 1472861 1520360) (quad 1568864 1618380 1668915 1720476))) (n (n (quad 1773069 1826700 1881375 1937099) (quad 1993877 2051714 2110614 2170581)) (n (quad 2231619 2293731 2356920 2421189) (quad 2486540 2552975 2620496 2689104)))))) (quadraticTree 7 2758800 70785 1089)) (quadraticTree 8 20670672 210177 1089)) (quadraticTree 9 110020944 488961 1089))
theorem rank_eq_64_35 : buildWUTables 64 35 = (baseRank_64_35, tailRank_64_35) := by decide +kernel
private theorem baseStats_64_35 : tailBase 64 35 = (34848, 1556544, 1283744, 75376224) := by decide +kernel
private theorem plateStats_64_35 : tailPlate 64 35 = (1089, 46288) := by decide +kernel
theorem groupStats_231_64_35 : statsWU 231 64 35 = (217800, 28541964, 9060128, 4486013532) :=
  statsWU_of_cached (by decide) baseStats_64_35 plateStats_64_35 (by decide +kernel)
theorem groupStats_232_64_35 : statsWU 232 64 35 = (218889, 28794612, 9106416, 4544627868) :=
  statsWU_of_cached (by decide) baseStats_64_35 plateStats_64_35 (by decide +kernel)

def baseRank_81_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1709 3454 5241) (quad 8727 12288 15925 21253)) (n (quad 26688 32234 39457 46819) (quad 54322 63487 72819 82320))) (n (n (quad 93465 104802 116333 129487) (quad 142855 156439 171622 187038)) (n (quad 202689 219912 237384 255107) (quad 274372 293899 313690 334990)))) (n (n (n (quad 356562 378408 401727 425325) (quad 449204 474517 500113 525995)) (n (quad 553270 580832 608683 637887) (quad 667379 697165 728260 759647))) (n (n (quad 791328 824278 857518 891057) (quad 925818 960873 996225 1032759)) (n (quad 1069584 1106711 1144973 1183530) (quad 1222387 1262339 1302583 1343132))))) (n (n (n (n (quad 1384729 1426622 1468818 1512022) (quad 1555519 1599324 1644090 1689153)) (n (quad 1734522 1780812 1827396 1874291) (quad 1922060 1970127 2018503 2067713))) (n (n (quad 2117218 2167037 2217643 2268548) (quad 2319765 2371729 2423989 2476566)) (n (quad 2529843 2583420 2637312 2691864) (quad 2746713 2801882 2857664 2913747)))) (n (n (n (quad 2970148 3027122 3084394 3141989) (quad 3200110 3258533 3317277 3376507)) (n (quad 3436036 3495891 3556185 3616782) (quad 3677703 3739023 3800643 3862592))) (n (n (quad 3924893 3987498 4050430 4113674) (quad 4177220 4241053 4305197 4369603)) (n (quad 4434295 4499259 4564484 4629956) (quad 4695700 4761666 4827879 4894326)))))) (n (n (n (n (n (quad 4960995 5027874 5094951 5162215) (quad 5229655 5297260 5365020 5432925)) (n (quad 5500965 5569131 5637414 5705805) (quad 5774296 5842879 5911546 5980290))) (n (n (quad 6049104 6117981 6186915 6255900) (quad 6324930 6394000 6463105 6532240)) (n (quad 6601401 6670584 6739785 6809001) (quad 6878229 6947466 7016710 7085959)))) (n (n (n (quad 7155211 7224465 7293720 7362975) (quad 7432230 7501485 7570740 7639995)) (n (quad 7709250 7778505 7847760 7917015) (quad 7986270 8055525 8124780 8194035))) (quadraticTree 4 8263290 69255 0))) (quadraticTree 6 9371370 69255 0))) (quadraticTree 8 13803690 69255 0)) (quadraticTree 9 31532970 69255 0))
def tailRank_81_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41040)) (n (quad 45147 49552 54269 59310) (quad 64690 70420 76516 82989))) (n (n (quad 89855 97125 104816 112938) (quad 121509 130539 140045 150038)) (n (quad 160535 171546 183089 195174) (quad 207818 221032 234833 249231))))) (n (n (n (n (quad 264244 279882 296162 313095) (quad 330698 348981 367962 387651)) (n (quad 408065 429215 451118 473784) (quad 497231 521469 546515 572380))) (n (n (quad 599081 626628 655039 684324) (quad 714500 745578 777575 810501)) (n (quad 844374 879204 915008 951797) (quad 989588 1028391 1068224 1109097)))) (n (n (n (quad 1151027 1194025 1238108 1283286) (quad 1329577 1376991 1425545 1475250)) (n (quad 1526123 1578174 1631421 1685874) (quad 1741550 1798460 1856621 1916043))) (n (n (quad 1976744 2038734 2102030 2166643) (quad 2232589 2299879 2368529 2438550)) (n (quad 2509957 2582762 2656979 2732620) (quad 2809699 2888228 2968220 3049688)))))) (n (n (n (n (n (quad 3132644 3217100 3303068 3390559) (quad 3479584 3570154 3662279 3755969)) (n (quad 3851234 3948083 4046525 4146569) (quad 4248223 4351495 4456393 4562924))) (n (n (quad 4671095 4780913 4892384 5005514) (quad 5120309 5236774 5354914 5474734)) (n (quad 5596238 5719430 5844314 5970893) (quad 6099170 6229148 6360829 6494215)))) (n (n (n (quad 6629308 6766109 6904619 7044839) (quad 7186769 7330409 7475759 7622819)) (n (quad 7771589 7922069 8074259 8228159) (quad 8383769 8541089 8700119 8860859))) (quadraticTree 4 9023309 164160 1710))) (quadraticTree 6 11855069 191520 1710))) (quadraticTree 8 27559709 300960 1710)) (quadraticTree 9 160419869 738720 1710))
theorem rank_eq_81_37 : buildWUTables 81 37 = (baseRank_81_37, tailRank_81_37) := by decide +kernel
private theorem baseStats_81_37 : tailBase 81 37 = (69255, 3925590, 3221868, 241098600) := by decide +kernel
private theorem plateStats_81_37 : tailPlate 81 37 = (1710, 91751) := by decide +kernel
theorem groupStats_262_81_37 : statsWU 262 81 37 = (380475, 57299820, 19920550, 10253824050) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_263_81_37 : statsWU 263 81 37 = (382185, 57749550, 20012301, 10372103040) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_264_81_37 : statsWU 264 81 37 = (383895, 58200990, 20104052, 10491283200) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_265_81_37 : statsWU 265 81 37 = (385605, 58654140, 20195803, 10611367950) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_266_81_37 : statsWU 266 81 37 = (387315, 59109000, 20287554, 10732360710) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_267_81_37 : statsWU 267 81 37 = (389025, 59565570, 20379305, 10854264900) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_268_81_37 : statsWU 268 81 37 = (390735, 60023850, 20471056, 10977083940) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_269_81_37 : statsWU 269 81 37 = (392445, 60483840, 20562807, 11100821250) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_270_81_37 : statsWU 270 81 37 = (394155, 60945540, 20654558, 11225480250) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_271_81_37 : statsWU 271 81 37 = (395865, 61408950, 20746309, 11351064360) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_273_81_37 : statsWU 273 81 37 = (399285, 62340900, 20929811, 11605021590) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_274_81_37 : statsWU 274 81 37 = (400995, 62809440, 21021562, 11733401550) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_276_81_37 : statsWU 276 81 37 = (404415, 63751650, 21205064, 11992981260) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_277_81_37 : statsWU 277 81 37 = (406125, 64225320, 21296815, 12124187850) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_278_81_37 : statsWU 278 81 37 = (407835, 64700700, 21388566, 12256343490) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_279_81_37 : statsWU 279 81 37 = (409545, 65177790, 21480317, 12389451600) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_288_81_37 : statsWU 288 81 37 = (424935, 69548550, 22306076, 13630850040) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_289_81_37 : statsWU 289 81 37 = (426645, 70042740, 22397827, 13773670950) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_290_81_37 : statsWU 290 81 37 = (428355, 70538640, 22489578, 13917481950) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_291_81_37 : statsWU 291 81 37 = (430065, 71036250, 22581329, 14062286460) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_292_81_37 : statsWU 292 81 37 = (431775, 71535570, 22673080, 14208087900) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_293_81_37 : statsWU 293 81 37 = (433485, 72036600, 22764831, 14354889690) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_294_81_37 : statsWU 294 81 37 = (435195, 72539340, 22856582, 14502695250) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)

def baseRank_82_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1762 3563 5404) (quad 9002 12676 16427 21927)) (n (quad 27537 33258 40717 48317) (quad 56059 65525 75160 84965))) (n (n (quad 96477 108183 120084 133672) (quad 147476 161497 177182 193102)) (n (quad 209258 227052 245097 263394) (quad 283300 303470 323905 345917)))) (n (n (n (quad 368203 390764 414867 439251) (quad 463917 490087 516542 543283)) (n (quad 571487 599977 628755 658953) (quad 689438 720211 752362 784799))) (n (n (quad 817526 851587 885935 920573) (quad 956503 992719 1029227 1066983)) (n (quad 1105026 1143361 1182902 1222729) (quad 1262850 1304133 1345703 1387567))))) (n (n (n (n (quad 1430551 1473821 1517387 1562029) (quad 1606958 1652183 1698442 1744987)) (n (quad 1791830 1839663 1887783 1936201) (quad 1985567 2035219 2085171 2136027))) (n (n (quad 2187170 2238613 2290918 2343509) (quad 2396402 2450113 2504111 2558411)) (n (quad 2613487 2668849 2724515 2780913) (quad 2837598 2894587 2952266 3010231)))) (n (n (n (quad 3068502 3127419 3186623 3246133) (quad 3306247 3366647 3427355 3488623)) (n (quad 3550178 3612041 3674422 3737089) (quad 3800066 3863517 3927255 3991303))) (n (n (quad 4055783 4120549 4185627 4251093) (quad 4316846 4382911 4449322 4516019)) (n (quad 4583030 4650343 4717943 4785857) (quad 4854031 4922492 4991226 5060220)))))) (n (n (n (n (n (quad 5129461 5198936 5268633 5338540) (quad 5408645 5478937 5549405 5620038)) (n (quad 5690826 5761759 5832827 5904021) (quad 5975332 6046751 6118270 6189881))) (n (n (quad 6261576 6333348 6405190 6477095) (quad 6549057 6621070 6693128 6765226)) (n (quad 6837359 6909522 6981711 7053922) (quad 7126151 7198395 7270651 7342916)))) (n (n (n (quad 7415188 7487465 7559745 7632027) (quad 7704310 7776593 7848876 7921159)) (n (quad 7993442 8065725 8138008 8210291) (quad 8282574 8354857 8427140 8499423))) (quadraticTree 4 8571706 72283 0))) (quadraticTree 6 9728234 72283 0))) (quadraticTree 8 14354346 72283 0)) (quadraticTree 9 32858794 72283 0))
def tailRank_82_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54284 59337) (quad 64732 70484 76606 83113))) (n (n (quad 90018 97336 105080 113265) (quad 121904 131012 140602 150689)) (n (quad 161286 172408 184068 196281) (quad 209060 222420 236374 250937))))) (n (n (n (n (quad 266122 281944 298416 315553) (quad 333368 351876 371090 391025)) (n (quad 411694 433112 455292 478249) (quad 501996 526548 551918 578121))) (n (n (quad 605170 633080 661864 691537) (quad 722112 753604 786026 819393)) (n (quad 853718 889016 925300 962585) (quad 1000884 1040212 1080582 1122009)))) (n (n (n (quad 1164506 1208088 1252768 1298561) (quad 1345480 1393540 1442754 1493137)) (n (quad 1544702 1597464 1651436 1706633) (quad 1763068 1820756 1879710 1939945))) (n (n (quad 2001474 2064312 2128472 2193969) (quad 2260816 2329028 2398618 2469601)) (n (quad 2541990 2615800 2691044 2767737) (quad 2845892 2925523 3006644 3089268)))))) (n (n (n (n (n (quad 3173408 3259077 3346287 3435050) (quad 3525378 3617282 3710773 3805862)) (n (quad 3902559 4000874 4100817 4202397) (quad 4305623 4410504 4517048 4625263))) (n (n (quad 4735157 4846737 4960010 5074983) (quad 5191662 5310053 5430162 5551994)) (n (quad 5675554 5800847 5927877 6056648) (quad 6187164 6319428 6453443 6589212)))) (n (n (n (quad 6726737 6866020 7007063 7149867) (quad 7294433 7440762 7588854 7738709)) (n (quad 7890327 8043708 8198852 8355759) (quad 8514429 8674862 8837058 9001017))) (quadraticTree 4 9166739 167485 1763))) (quadraticTree 6 12058059 195693 1763))) (quadraticTree 8 28136619 308525 1763)) (quadraticTree 9 164663339 759853 1763))
theorem rank_eq_82_40 : buildWUTables 82 40 = (baseRank_82_40, tailRank_82_40) := by decide +kernel
private theorem baseStats_82_40 : tailBase 82 40 = (72283, 4150102, 3420261, 258092622) := by decide +kernel
private theorem plateStats_82_40 : tailPlate 82 40 = (1763, 96063) := by decide +kernel
theorem groupStats_235_82_40 : statsWU 235 82 40 = (343785, 47183169, 18213963, 7615389569) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_236_82_40 : statsWU 236 82 40 = (345548, 47599237, 18310026, 7713581617) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_255_82_40 : statsWU 255 82 40 = (379045, 55839499, 20135223, 9741690979) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_256_82_40 : statsWU 256 82 40 = (380808, 56290827, 20231286, 9857230947) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_257_82_40 : statsWU 257 82 40 = (382571, 56743918, 20327349, 9973675334) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_258_82_40 : statsWU 258 82 40 = (384334, 57198772, 20423412, 10091027666) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_259_82_40 : statsWU 259 82 40 = (386097, 57655389, 20519475, 10209291469) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_260_82_40 : statsWU 260 82 40 = (387860, 58113769, 20615538, 10328470269) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_261_82_40 : statsWU 261 82 40 = (389623, 58573912, 20711601, 10448567592) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_262_82_40 : statsWU 262 82 40 = (391386, 59035818, 20807664, 10569586964) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_263_82_40 : statsWU 263 82 40 = (393149, 59499487, 20903727, 10691531911) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_264_82_40 : statsWU 264 82 40 = (394912, 59964919, 20999790, 10814405959) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_265_82_40 : statsWU 265 82 40 = (396675, 60432114, 21095853, 10938212634) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_266_82_40 : statsWU 266 82 40 = (398438, 60901072, 21191916, 11062955462) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_267_82_40 : statsWU 267 82 40 = (400201, 61371793, 21287979, 11188637969) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_268_82_40 : statsWU 268 82 40 = (401964, 61844277, 21384042, 11315263681) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_269_82_40 : statsWU 269 82 40 = (403727, 62318524, 21480105, 11442836124) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_270_82_40 : statsWU 270 82 40 = (405490, 62794534, 21576168, 11571358824) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_271_82_40 : statsWU 271 82 40 = (407253, 63272307, 21672231, 11700835307) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_272_82_40 : statsWU 272 82 40 = (409016, 63751843, 21768294, 11831269099) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_273_82_40 : statsWU 273 82 40 = (410779, 64233142, 21864357, 11962663726) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_274_82_40 : statsWU 274 82 40 = (412542, 64716204, 21960420, 12095022714) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_275_82_40 : statsWU 275 82 40 = (414305, 65201029, 22056483, 12228349589) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_276_82_40 : statsWU 276 82 40 = (416068, 65687617, 22152546, 12362647877) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_277_82_40 : statsWU 277 82 40 = (417831, 66175968, 22248609, 12497921104) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_278_82_40 : statsWU 278 82 40 = (419594, 66666082, 22344672, 12634172796) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_279_82_40 : statsWU 279 82 40 = (421357, 67157959, 22440735, 12771406479) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_280_82_40 : statsWU 280 82 40 = (423120, 67651599, 22536798, 12909625679) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_281_82_40 : statsWU 281 82 40 = (424883, 68147002, 22632861, 13048833922) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_282_82_40 : statsWU 282 82 40 = (426646, 68644168, 22728924, 13189034734) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_283_82_40 : statsWU 283 82 40 = (428409, 69143097, 22824987, 13330231641) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_284_82_40 : statsWU 284 82 40 = (430172, 69643789, 22921050, 13472428169) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_285_82_40 : statsWU 285 82 40 = (431935, 70146244, 23017113, 13615627844) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_286_82_40 : statsWU 286 82 40 = (433698, 70650462, 23113176, 13759834192) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_287_82_40 : statsWU 287 82 40 = (435461, 71156443, 23209239, 13905050739) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_288_82_40 : statsWU 288 82 40 = (437224, 71664187, 23305302, 14051281011) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_289_82_40 : statsWU 289 82 40 = (438987, 72173694, 23401365, 14198528534) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_290_82_40 : statsWU 290 82 40 = (440750, 72684964, 23497428, 14346796834) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_291_82_40 : statsWU 291 82 40 = (442513, 73197997, 23593491, 14496089437) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_292_82_40 : statsWU 292 82 40 = (444276, 73712793, 23689554, 14646409869) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)

end Koala7000.Anchor25QCert
