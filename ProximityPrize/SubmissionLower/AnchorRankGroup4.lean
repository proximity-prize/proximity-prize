import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_42_18 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 474 965 1478) (quad 2456 3470 4521 6029)) (n (quad 7586 9195 11248 13362) (quad 15539 18145 20821 23568))) (n (n (quad 26726 29960 33270 36970) (quad 40750 44609 48837 53147)) (n (quad 57540 62278 67102 72009) (quad 77240 82556 87959 93659)))) (n (n (n (quad 99448 105322 111472 117709) (quad 124035 130610 137276 144029)) (n (quad 151010 158080 165241 172603) (quad 180058 187602 195326 203141))) (n (n (quad 211049 219110 227266 235513) (quad 243892 252364 260931 269603)) (n (quad 278372 287234 296180 305222) (quad 314336 323533 332806 342150))))) (n (n (n (n (quad 351557 361040 370574 380171) (quad 389825 399530 409280 419070)) (n (quad 428895 438750 448631 458534) (quad 468455 478391 488339 498296))) (n (n (quad 508260 518229 528201 538175) (quad 548150 558125 568100 578075)) (n (quad 588050 598025 608000 617975) (quad 627950 637925 647900 657875)))) (quadraticTree 5 667850 9975 0))) (quadraticTree 7 987050 9975 0)) (quadraticTree 8 2263850 9975 0)) (quadraticTree 9 4817450 9975 0))
def tailRank_42_18 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3513 4183 4942 5798)) (n (quad 6756 7825 9010 10320) (quad 11760 13340 15064 16943)))) (n (n (n (quad 18981 21188 23569 26134) (quad 28887 31839 34994 38362)) (n (quad 41948 45762 49808 54097) (quad 58633 63426 68481 73808))) (n (n (quad 79411 85301 91482 97964) (quad 104752 111856 119280 127035)) (n (quad 135125 143560 152345 161489) (quad 170997 180878 191137 201782))))) (n (n (n (n (quad 212819 224255 236096 248349) (quad 261020 274115 287640 301600)) (n (quad 316000 330845 346139 361886) (quad 378090 394754 411881 429474))) (n (n (quad 447535 466066 485069 504545) (quad 524495 544920 565820 587195)) (n (quad 609045 631370 654170 677445) (quad 701195 725420 750120 775295)))) (quadraticTree 5 800945 26125 475))) (quadraticTree 7 1872545 41325 475)) (quadraticTree 8 11022945 102125 475)) (quadraticTree 9 52670945 223725 475))
theorem rank_eq_42_18 : buildWUTables 42 18 = (baseRank_42_18, tailRank_42_18) := by
  decide +kernel
private theorem baseStats_42_18 : tailBase 42 18 = (9975, 289750, 236360, 9153250) := by decide +kernel
private theorem plateStats_42_18 : tailPlate 42 18 = (475, 13110) := by decide +kernel
theorem groupStats_167_42_18 : statsWU 167 42 18 = (69825, 6544075, 1888220, 741906775) :=
  statsWU_of_cached (by decide) baseStats_42_18 plateStats_42_18 (by decide +kernel)
theorem groupStats_168_42_18 : statsWU 168 42 18 = (70300, 6623875, 1901330, 755313175) :=
  statsWU_of_cached (by decide) baseStats_42_18 plateStats_42_18 (by decide +kernel)
theorem groupStats_169_42_18 : statsWU 169 42 18 = (70775, 6704150, 1914440, 768879650) :=
  statsWU_of_cached (by decide) baseStats_42_18 plateStats_42_18 (by decide +kernel)
theorem groupStats_170_42_18 : statsWU 170 42 18 = (71250, 6784900, 1927550, 782607150) :=
  statsWU_of_cached (by decide) baseStats_42_18 plateStats_42_18 (by decide +kernel)

def baseRank_43_21 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 505 1030 1575) (quad 2621 3704 4824 6438)) (n (quad 8103 9819 12019 14281) (quad 16605 19400 22265 25200))) (n (n (quad 28590 32055 35595 39571) (quad 43624 47754 52298 56919)) (n (quad 61617 66707 71873 77117) (quad 82730 88419 94186 100300)))) (n (n (n (quad 106489 112757 119349 126016) (quad 132762 139810 146932 154134)) (n (quad 161615 169170 176805 184697) (quad 192662 200708 208988 217341))) (n (n (quad 225775 234421 243139 251939) (quad 260928 269989 279132 288442)) (n (quad 297823 307287 316895 326574) (quad 336336 346220 356174 366212))))) (n (n (n (n (quad 376349 386556 396847 407215) (quad 417653 428154 438712 449321)) (n (quad 459975 470669 481398 492157) (quad 502942 513749 524574 535414))) (n (n (quad 546266 557127 567995 578868) (quad 589744 600622 611501 622380)) (n (quad 633259 644138 655017 665896) (quad 676775 687654 698533 709412)))) (quadraticTree 5 720291 10879 0))) (quadraticTree 7 1068419 10879 0)) (quadraticTree 8 2460931 10879 0)) (quadraticTree 9 5245955 10879 0))
def tailRank_43_21 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5813)) (n (quad 6783 7867 9073 10408) (quad 11880 13496 15264 17191)))) (n (n (n (quad 19285 21553 24003 26642) (quad 29478 32518 35770 39241)) (n (quad 42939 46871 51045 55468) (quad 60148 65092 70308 75803))) (n (n (quad 81585 87661 94039 100726) (quad 107730 115058 122718 130717)) (n (quad 139063 147763 156825 166256) (quad 176064 186256 196840 207823))))) (n (n (n (n (quad 219213 231017 243243 255898) (quad 268989 282523 296506 310944)) (n (quad 325843 341208 357044 373356) (quad 390148 407424 425188 443443))) (n (n (quad 462192 481438 501183 521429) (quad 542178 563431 585189 607453)) (n (quad 630223 653499 677281 701569) (quad 726363 751663 777469 803781)))) (quadraticTree 5 830599 27324 506))) (quadraticTree 7 1955943 43516 506)) (quadraticTree 8 11638759 108284 506)) (quadraticTree 9 55875303 237820 506))
theorem rank_eq_43_21 : buildWUTables 43 21 = (baseRank_43_21, tailRank_43_21) := by
  decide +kernel
private theorem baseStats_43_21 : tailBase 43 21 = (10879, 324093, 267421, 10489633) := by decide +kernel
private theorem plateStats_43_21 : tailPlate 43 21 = (506, 14421) := by decide +kernel
theorem groupStats_179_43_21 : statsWU 179 43 21 = (80201, 8018835, 2243098, 973025603) :=
  statsWU_of_cached (by decide) baseStats_43_21 plateStats_43_21 (by decide +kernel)
theorem groupStats_180_43_21 : statsWU 180 43 21 = (80707, 8109915, 2257519, 989420003) :=
  statsWU_of_cached (by decide) baseStats_43_21 plateStats_43_21 (by decide +kernel)
theorem groupStats_181_43_21 : statsWU 181 43 21 = (81213, 8201501, 2271940, 1005997069) :=
  statsWU_of_cached (by decide) baseStats_43_21 plateStats_43_21 (by decide +kernel)

def baseRank_62_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1019 2066 3144) (quad 5234 7380 9583 12790)) (n (quad 16077 19445 23806 28268) (quad 32832 38375 44037 49819))) (n (n (quad 56563 63441 70454 78409) (quad 86510 94758 103925 113247)) (n (quad 122725 133096 143628 154322) (quad 165880 177602 189489 202209)))) (n (n (n (quad 215094 228147 242000 256020) (quad 270208 285165 300287 315580)) (n (quad 331607 347801 364165 381232) (quad 398464 415869 433942 452182))) (n (n (quad 470594 489643 508857 528246) (quad 548237 568395 588727 609630)) (n (quad 630698 651943 673724 695672) (quad 717796 740425 763219 786192))))) (n (n (n (n (quad 809635 833245 857033 881260) (quad 905652 930225 955202 980346)) (n (quad 1005670 1031367 1057229 1083274) (quad 1109657 1136207 1162939 1189978))) (n (n (quad 1217182 1244571 1272232 1300060) (quad 1328072 1356325 1384743 1413348)) (n (quad 1442159 1471137 1500301 1529640) (quad 1559145 1588805 1618640 1648610)))) (n (n (n (quad 1678735 1709005 1739410 1769941) (quad 1800589 1831345 1862201 1893149)) (n (quad 1924181 1955290 1986469 2017711) (quad 2049010 2080360 2111755 2143190))) (n (n (quad 2174660 2206160 2237686 2269234) (quad 2300800 2332381 2363974 2395576)) (n (quad 2427185 2458799 2490416 2522035) (quad 2553655 2585275 2616895 2648515)))))) (quadraticTree 7 2680135 31620 0)) (quadraticTree 8 6727495 31620 0)) (quadraticTree 9 14822215 31620 0))
def tailRank_62_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17390)))) (n (n (n (quad 19566 21937 24515 27309) (quad 30331 33590 37099 40866)) (n (quad 44904 49222 53832 58743) (quad 63968 69515 75397 81623))) (n (n (quad 88205 95152 102477 110188) (quad 118298 126816 135754 145121)) (n (quad 154930 165189 175911 187105) (quad 198783 210954 223631 236822))))) (n (n (n (n (quad 250540 264794 279596 294955) (quad 310884 327391 344489 362187)) (n (quad 380497 399428 418993 439200) (quad 460062 481588 503790 526677))) (n (n (quad 550262 574553 599563 625301) (quad 651779 679006 706995 735754)) (n (quad 765296 795630 826768 858719) (quad 891495 925105 959560 994870)))) (n (n (n (quad 1031045 1068095 1106030 1144859) (quad 1184591 1225235 1266799 1309291)) (n (quad 1352719 1397090 1442411 1488689) (quad 1535930 1584140 1633325 1683490))) (n (n (quad 1734640 1786780 1839914 1894046) (quad 1949180 2005319 2062466 2120624)) (n (quad 2179795 2239981 2301184 2363405) (quad 2426645 2490905 2556185 2622485)))))) (quadraticTree 7 2689805 68340 1020)) (quadraticTree 8 19727885 198900 1020)) (quadraticTree 9 103939085 460020 1020))
theorem rank_eq_62_29 : buildWUTables 62 29 = (baseRank_62_29, tailRank_62_29) := by
  decide +kernel
private theorem baseStats_62_29 : tailBase 62 29 = (31620, 1367225, 1124775, 64112525) := by decide +kernel
private theorem plateStats_62_29 : tailPlate 62 29 = (1020, 41915) := by decide +kernel
theorem groupStats_141_62_29 : statsWU 141 62 29 = (113220, 9649625, 4477975, 948289325) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem groupStats_142_62_29 : statsWU 142 62 29 = (114240, 9794465, 4519890, 968856605) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem groupStats_143_62_29 : statsWU 143 62 29 = (115260, 9940325, 4561805, 989714585) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem groupStats_144_62_29 : statsWU 144 62 29 = (116280, 10087205, 4603720, 1010865305) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem groupStats_145_62_29 : statsWU 145 62 29 = (117300, 10235105, 4645635, 1032310805) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem groupStats_146_62_29 : statsWU 146 62 29 = (118320, 10384025, 4687550, 1054053125) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem groupStats_172_62_29 : statsWU 172 62 29 = (144840, 14613965, 5777340, 1730220305) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem groupStats_180_62_29 : statsWU 180 62 29 = (153000, 16054205, 6112660, 1984465505) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem groupStats_184_62_29 : statsWU 184 62 29 = (157080, 16798805, 6280320, 2120360105) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem groupStats_185_62_29 : statsWU 185 62 29 = (158100, 16987505, 6322235, 2155269605) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem groupStats_186_62_29 : statsWU 186 62 29 = (159120, 17177225, 6364150, 2190557525) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem groupStats_209_62_29 : statsWU 209 62 29 = (182580, 21822305, 7328195, 3111315605) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem groupStats_226_62_29 : statsWU 226 62 29 = (199920, 25602425, 8040750, 3935797925) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem groupStats_228_62_29 : statsWU 228 62 29 = (201960, 26066525, 8124580, 4041381185) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem groupStats_229_62_29 : statsWU 229 62 29 = (202980, 26300105, 8166495, 4094871005) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem groupStats_230_62_29 : statsWU 230 62 29 = (204000, 26534705, 8208410, 4148829005) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)

def baseRank_63_32 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1055 2140 3255) (quad 5421 7644 9924 13248)) (n (quad 16653 20139 24659 29281) (quad 34005 39750 45615 51600))) (n (n (quad 58590 65715 72975 81221) (quad 89614 98154 107658 117318)) (n (quad 127134 137889 148806 159885) (quad 171875 184030 196350 209550)))) (n (n (n (quad 222915 236446 250824 265367) (quad 280076 295600 311288 327143)) (n (quad 343780 360581 377549 395267) (quad 413148 431197 449963 468892))) (n (n (quad 487989 507771 527715 547828) (quad 568593 589520 610616 632332)) (n (quad 654209 676256 698890 721685) (quad 744650 768170 791850 815701))))) (n (n (n (n (quad 840074 864607 889311 914505) (quad 939858 965383 991365 1017506)) (n (quad 1043819 1070557 1097453 1124522) (quad 1151983 1179602 1207394 1235546))) (n (n (quad 1263855 1292338 1321148 1350115) (quad 1379256 1408692 1438284 1468051)) (n (quad 1498080 1528265 1558625 1589215) (quad 1619960 1650881 1681999 1713272)))) (n (n (n (quad 1744721 1776335 1808104 1840018) (quad 1872067 1904242 1936534 1968934)) (n (quad 2001434 2034026 2066702 2099455) (quad 2132278 2165164 2198107 2231101))) (n (n (quad 2264140 2297219 2330333 2363477) (quad 2396647 2429839 2463049 2496274)) (n (quad 2529511 2562757 2596010 2629268) (quad 2662529 2695792 2729056 2762320)))))) (quadraticTree 7 2795584 33264 0)) (quadraticTree 8 7053376 33264 0)) (quadraticTree 9 15568960 33264 0))
def tailRank_63_32 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21944 24528 27331) (quad 30364 33638 37164 40952)) (n (quad 45014 49360 54001 58948) (quad 64212 69803 75733 82012))) (n (n (quad 88651 95661 103053 110837) (quad 119025 127627 136654 146117)) (n (quad 156027 166394 177230 188545) (quad 200350 212656 225474 238814))))) (n (n (n (n (quad 252688 267106 282079 297618) (quad 313734 330437 347739 365650)) (n (quad 384181 403343 423147 443603) (quad 464723 486517 508996 532171))) (n (n (quad 556053 580652 605980 632047) (quad 658864 686442 714792 743924)) (n (quad 773850 804580 836125 868496) (quad 901704 935759 970673 1006456)))) (n (n (n (quad 1043119 1080673 1119128 1158494) (quad 1198781 1239998 1282154 1325258)) (n (quad 1369318 1414342 1460338 1507313) (quad 1555274 1604228 1654181 1705139))) (n (n (quad 1757108 1810093 1864099 1919131) (quad 1975193 2032289 2090423 2149598)) (n (quad 2209817 2271083 2333398 2396764) (quad 2461183 2526656 2593184 2660768)))))) (quadraticTree 7 2729408 69696 1056)) (quadraticTree 8 20233664 204864 1056)) (quadraticTree 9 107146688 475200 1056))
theorem rank_eq_63_32 : buildWUTables 63 32 = (baseRank_63_32, tailRank_63_32) := by
  decide +kernel
private theorem baseStats_63_32 : tailBase 63 32 = (33264, 1462208, 1205776, 69689488) := by decide +kernel
private theorem plateStats_63_32 : tailPlate 63 32 = (1056, 44176) := by decide +kernel
theorem groupStats_229_63_32 : statsWU 229 63 32 = (209616, 27209600, 8583168, 4238650768) :=
  statsWU_of_cached (by decide) baseStats_63_32 plateStats_63_32 (by decide +kernel)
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
theorem groupStats_238_63_32 : statsWU 238 63 32 = (219120, 29433536, 8980752, 4759115152) :=
  statsWU_of_cached (by decide) baseStats_63_32 plateStats_63_32 (by decide +kernel)
theorem groupStats_243_63_32 : statsWU 243 63 32 = (224400, 30706016, 9201632, 5065793392) :=
  statsWU_of_cached (by decide) baseStats_63_32 plateStats_63_32 (by decide +kernel)
theorem groupStats_244_63_32 : statsWU 244 63 32 = (225456, 30963680, 9245808, 5128663408) :=
  statsWU_of_cached (by decide) baseStats_63_32 plateStats_63_32 (by decide +kernel)
theorem groupStats_245_63_32 : statsWU 245 63 32 = (226512, 31222400, 9289984, 5192049808) :=
  statsWU_of_cached (by decide) baseStats_63_32 plateStats_63_32 (by decide +kernel)
theorem groupStats_246_63_32 : statsWU 246 63 32 = (227568, 31482176, 9334160, 5255954704) :=
  statsWU_of_cached (by decide) baseStats_63_32 plateStats_63_32 (by decide +kernel)

def baseRank_64_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1088 2207 3356) (quad 5589 7881 10230 13656)) (n (quad 17166 20757 25415 30179) (quad 35045 40965 47010 53175))) (n (n (quad 60378 67722 75201 83699) (quad 92351 101150 110946 120906)) (n (quad 131022 142110 153369 164790) (quad 177155 189695 202400 216018)))) (n (n (n (quad 229812 243771 258610 273625) (quad 288805 304832 321035 337403)) (n (quad 354585 371943 389466 407770) (quad 426250 444895 464288 483857))) (n (n (quad 503591 524040 544665 565455) (quad 586927 608575 630388 652850)) (n (quad 675488 698291 721710 745305) (quad 769065 793408 817927 842611))))) (n (n (n (n (quad 867845 893255 918830 944922) (quad 971190 997623 1024540 1051633)) (n (quad 1078891 1106600 1134485 1162535) (quad 1191003 1219647 1248456 1277650))) (n (n (quad 1307020 1336555 1366442 1396505) (quad 1426733 1457280 1488003 1518891)) (n (quad 1550065 1581415 1612930 1644698) (quad 1676642 1708751 1741080 1773585)))) (n (n (n (quad 1806255 1839112 1872145 1905343) (quad 1938696 1972194 2005827 2039586)) (n (quad 2073462 2107446 2141530 2175706) (quad 2209966 2244303 2278710 2313180))) (n (n (quad 2347707 2382285 2416908 2451571) (quad 2486269 2520997 2555751 2590527)) (n (quad 2625321 2660130 2694951 2729781) (quad 2764618 2799460 2834305 2869152)))))) (quadraticTree 7 2904000 34848 0)) (quadraticTree 8 7364544 34848 0)) (quadraticTree 9 16285632 34848 0))
def tailRank_64_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24530 27335) (quad 30371 33649 37180 40975)) (n (quad 45045 49401 54054 59015) (quad 64295 69905 75856 82159))) (n (n (quad 88825 95865 103290 111111) (quad 119339 127985 137060 146575)) (n (quad 156541 166969 177870 189255) (quad 201135 213521 226424 239855))))) (n (n (n (n (quad 253825 268345 283426 299079) (quad 315315 332145 349580 367631)) (n (quad 386309 405625 425590 446215) (quad 467511 489489 512160 535535))) (n (n (quad 559625 584441 609994 636295) (quad 663355 691185 719796 749199)) (n (quad 779405 810425 842270 874951) (quad 908479 942865 978120 1014255)))) (n (n (n (quad 1051281 1089209 1128050 1167815) (quad 1208514 1250157 1292754 1336314)) (n (quad 1380846 1426359 1472861 1520360) (quad 1568864 1618380 1668915 1720476))) (n (n (quad 1773069 1826700 1881375 1937099) (quad 1993877 2051714 2110614 2170581)) (n (quad 2231619 2293731 2356920 2421189) (quad 2486540 2552975 2620496 2689104)))))) (quadraticTree 7 2758800 70785 1089)) (quadraticTree 8 20670672 210177 1089)) (quadraticTree 9 110020944 488961 1089))
theorem rank_eq_64_35 : buildWUTables 64 35 = (baseRank_64_35, tailRank_64_35) := by
  decide +kernel
private theorem baseStats_64_35 : tailBase 64 35 = (34848, 1556544, 1283744, 75376224) := by decide +kernel
private theorem plateStats_64_35 : tailPlate 64 35 = (1089, 46288) := by decide +kernel
theorem groupStats_236_64_35 : statsWU 236 64 35 = (223245, 29816094, 9291568, 4784170842) :=
  statsWU_of_cached (by decide) baseStats_64_35 plateStats_64_35 (by decide +kernel)
theorem groupStats_237_64_35 : statsWU 237 64 35 = (224334, 30074187, 9337856, 4845338883) :=
  statsWU_of_cached (by decide) baseStats_64_35 plateStats_64_35 (by decide +kernel)
theorem groupStats_241_64_35 : statsWU 241 64 35 = (228690, 31117449, 9523008, 5095205577) :=
  statsWU_of_cached (by decide) baseStats_64_35 plateStats_64_35 (by decide +kernel)
theorem groupStats_242_64_35 : statsWU 242 64 35 = (229779, 31380987, 9569296, 5158981773) :=
  statsWU_of_cached (by decide) baseStats_64_35 plateStats_64_35 (by decide +kernel)
theorem groupStats_254_64_35 : statsWU 254 64 35 = (242847, 34628385, 10124752, 5966115903) :=
  statsWU_of_cached (by decide) baseStats_64_35 plateStats_64_35 (by decide +kernel)
theorem groupStats_255_64_35 : statsWU 255 64 35 = (243936, 34906080, 10171040, 6036928128) :=
  statsWU_of_cached (by decide) baseStats_64_35 plateStats_64_35 (by decide +kernel)
theorem groupStats_256_64_35 : statsWU 256 64 35 = (245025, 35184864, 10217328, 6108296832) :=
  statsWU_of_cached (by decide) baseStats_64_35 plateStats_64_35 (by decide +kernel)
theorem groupStats_257_64_35 : statsWU 257 64 35 = (246114, 35464737, 10263616, 6180224193) :=
  statsWU_of_cached (by decide) baseStats_64_35 plateStats_64_35 (by decide +kernel)

def baseRank_81_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1709 3454 5241) (quad 8727 12288 15925 21253)) (n (quad 26688 32234 39457 46819) (quad 54322 63487 72819 82320))) (n (n (quad 93465 104802 116333 129487) (quad 142855 156439 171622 187038)) (n (quad 202689 219912 237384 255107) (quad 274372 293899 313690 334990)))) (n (n (n (quad 356562 378408 401727 425325) (quad 449204 474517 500113 525995)) (n (quad 553270 580832 608683 637887) (quad 667379 697165 728260 759647))) (n (n (quad 791328 824278 857518 891057) (quad 925818 960873 996225 1032759)) (n (quad 1069584 1106711 1144973 1183530) (quad 1222387 1262339 1302583 1343132))))) (n (n (n (n (quad 1384729 1426622 1468818 1512022) (quad 1555519 1599324 1644090 1689153)) (n (quad 1734522 1780812 1827396 1874291) (quad 1922060 1970127 2018503 2067713))) (n (n (quad 2117218 2167037 2217643 2268548) (quad 2319765 2371729 2423989 2476566)) (n (quad 2529843 2583420 2637312 2691864) (quad 2746713 2801882 2857664 2913747)))) (n (n (n (quad 2970148 3027122 3084394 3141989) (quad 3200110 3258533 3317277 3376507)) (n (quad 3436036 3495891 3556185 3616782) (quad 3677703 3739023 3800643 3862592))) (n (n (quad 3924893 3987498 4050430 4113674) (quad 4177220 4241053 4305197 4369603)) (n (quad 4434295 4499259 4564484 4629956) (quad 4695700 4761666 4827879 4894326)))))) (n (n (n (n (n (quad 4960995 5027874 5094951 5162215) (quad 5229655 5297260 5365020 5432925)) (n (quad 5500965 5569131 5637414 5705805) (quad 5774296 5842879 5911546 5980290))) (n (n (quad 6049104 6117981 6186915 6255900) (quad 6324930 6394000 6463105 6532240)) (n (quad 6601401 6670584 6739785 6809001) (quad 6878229 6947466 7016710 7085959)))) (n (n (n (quad 7155211 7224465 7293720 7362975) (quad 7432230 7501485 7570740 7639995)) (n (quad 7709250 7778505 7847760 7917015) (quad 7986270 8055525 8124780 8194035))) (quadraticTree 4 8263290 69255 0))) (quadraticTree 6 9371370 69255 0))) (quadraticTree 8 13803690 69255 0)) (quadraticTree 9 31532970 69255 0))
def tailRank_81_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41040)) (n (quad 45147 49552 54269 59310) (quad 64690 70420 76516 82989))) (n (n (quad 89855 97125 104816 112938) (quad 121509 130539 140045 150038)) (n (quad 160535 171546 183089 195174) (quad 207818 221032 234833 249231))))) (n (n (n (n (quad 264244 279882 296162 313095) (quad 330698 348981 367962 387651)) (n (quad 408065 429215 451118 473784) (quad 497231 521469 546515 572380))) (n (n (quad 599081 626628 655039 684324) (quad 714500 745578 777575 810501)) (n (quad 844374 879204 915008 951797) (quad 989588 1028391 1068224 1109097)))) (n (n (n (quad 1151027 1194025 1238108 1283286) (quad 1329577 1376991 1425545 1475250)) (n (quad 1526123 1578174 1631421 1685874) (quad 1741550 1798460 1856621 1916043))) (n (n (quad 1976744 2038734 2102030 2166643) (quad 2232589 2299879 2368529 2438550)) (n (quad 2509957 2582762 2656979 2732620) (quad 2809699 2888228 2968220 3049688)))))) (n (n (n (n (n (quad 3132644 3217100 3303068 3390559) (quad 3479584 3570154 3662279 3755969)) (n (quad 3851234 3948083 4046525 4146569) (quad 4248223 4351495 4456393 4562924))) (n (n (quad 4671095 4780913 4892384 5005514) (quad 5120309 5236774 5354914 5474734)) (n (quad 5596238 5719430 5844314 5970893) (quad 6099170 6229148 6360829 6494215)))) (n (n (n (quad 6629308 6766109 6904619 7044839) (quad 7186769 7330409 7475759 7622819)) (n (quad 7771589 7922069 8074259 8228159) (quad 8383769 8541089 8700119 8860859))) (quadraticTree 4 9023309 164160 1710))) (quadraticTree 6 11855069 191520 1710))) (quadraticTree 8 27559709 300960 1710)) (quadraticTree 9 160419869 738720 1710))
theorem rank_eq_81_37 : buildWUTables 81 37 = (baseRank_81_37, tailRank_81_37) := by
  decide +kernel
private theorem baseStats_81_37 : tailBase 81 37 = (69255, 3925590, 3221868, 241098600) := by decide +kernel
private theorem plateStats_81_37 : tailPlate 81 37 = (1710, 91751) := by decide +kernel
theorem groupStats_213_81_37 : statsWU 213 81 37 = (296685, 37357800, 15424751, 5490865290) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_237_81_37 : statsWU 237 81 37 = (337725, 46612320, 17626775, 7579726050) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_238_81_37 : statsWU 238 81 37 = (339435, 47019300, 17718526, 7676587290) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_243_81_37 : statsWU 243 81 37 = (347985, 49079850, 18177281, 8173196940) :=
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
theorem groupStats_270_81_37 : statsWU 270 81 37 = (394155, 60945540, 20654558, 11225480250) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_271_81_37 : statsWU 271 81 37 = (395865, 61408950, 20746309, 11351064360) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_272_81_37 : statsWU 272 81 37 = (397575, 61874070, 20838060, 11477577000) :=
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
theorem groupStats_280_81_37 : statsWU 280 81 37 = (411255, 65656590, 21572068, 12523515600) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_281_81_37 : statsWU 281 81 37 = (412965, 66137100, 21663819, 12658538910) :=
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
theorem rank_eq_82_40 : buildWUTables 82 40 = (baseRank_82_40, tailRank_82_40) := by
  decide +kernel
private theorem baseStats_82_40 : tailBase 82 40 = (72283, 4150102, 3420261, 258092622) := by decide +kernel
private theorem plateStats_82_40 : tailPlate 82 40 = (1763, 96063) := by decide +kernel
theorem groupStats_233_82_40 : statsWU 233 82 40 = (340259, 46356322, 18021837, 7421493066) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_234_82_40 : statsWU 234 82 40 = (342022, 46768864, 18117900, 7518027894) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_235_82_40 : statsWU 235 82 40 = (343785, 47183169, 18213963, 7615389569) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_236_82_40 : statsWU 236 82 40 = (345548, 47599237, 18310026, 7713581617) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_237_82_40 : statsWU 237 82 40 = (347311, 48017068, 18406089, 7812607564) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_241_82_40 : statsWU 241 82 40 = (354363, 49706022, 18790341, 8217120862) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_246_82_40 : statsWU 246 82 40 = (363178, 51856882, 19270656, 8741948332) :=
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

def baseRank_84_46 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1848 3737 5666) (quad 9439 13291 17220 22986)) (n (quad 28866 34857 42675 50639) (quad 58745 68665 78760 89025))) (n (n (quad 101088 113352 125811 140049) (quad 154511 169190 185626 202306)) (n (quad 219222 237870 256779 275940) (quad 296805 317945 339350 362428)))) (n (n (n (quad 385792 409431 434709 460281) (quad 486135 513591 541346 569387)) (n (quad 598990 628894 659085 690795) (quad 722806 755104 788878 822953))) (n (n (quad 857315 893110 929206 965589) (quad 1003362 1041436 1079797 1119505)) (n (quad 1159514 1199810 1241410 1283311) (quad 1325499 1368948 1412698 1456735))))) (n (n (n (n (quad 1501990 1547546 1593389 1640407) (quad 1687726 1735332 1784070 1833109)) (n (quad 1882435 1932850 1983566 2034569) (quad 2086618 2138968 2191605 2245245))) (n (n (quad 2299186 2353414 2408602 2464091) (quad 2519867 2576560 2633554 2690835)) (n (quad 2748990 2807446 2866189 2925763) (quad 2985638 3045800 3106750 3168001)))) (n (n (n (quad 3229539 3291822 3354406 3417277) (quad 3480850 3544724 3608885 3673705)) (n (quad 3738826 3804234 3870258 3936583) (quad 4003195 4070380 4137866 4205639))) (n (n (quad 4273942 4342546 4411437 4480815) (quad 4550494 4620460 4690870 4761581)) (n (quad 4832579 4903978 4975678 5047665) (quad 5120010 5192656 5265589 5338837)))))) (n (n (n (n (n (quad 5412386 5486222 5560331 5634700) (quad 5709316 5784166 5859238 5934520)) (n (quad 6010000 6085667 6161510 6237518) (quad 6313681 6389989 6466432 6543001))) (n (n (quad 6619687 6696481 6773375 6850361) (quad 6927431 7004578 7081795 7159075)) (n (quad 7236412 7313800 7391233 7468706) (quad 7546214 7623752 7701316 7778902)))) (n (n (n (quad 7856506 7934125 8011756 8089396) (quad 8167043 8244695 8322350 8400007)) (n (quad 8477665 8555323 8632981 8710639) (quad 8788297 8865955 8943613 9021271))) (quadraticTree 4 9098929 77658 0))) (quadraticTree 6 10341457 77658 0))) (quadraticTree 8 15311569 77658 0)) (quadraticTree 9 35192017 77658 0))
def tailRank_84_46 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64739 70496 76626 83143))) (n (n (quad 90061 97395 105159 113367) (quad 122034 131174 140801 150930)) (n (quad 161575 172750 184470 196749) (quad 209601 223041 237083 251741))))) (n (n (n (n (quad 267030 282964 299557 316824) (quad 334779 353436 372810 392915)) (n (quad 413765 435375 457759 480931) (quad 504906 529698 555321 581790))) (n (n (quad 609119 637322 666414 696409) (quad 727321 759165 791955 825705)) (n (quad 860430 896144 932861 970596) (quad 1009363 1049176 1090050 1131999)))) (n (n (n (quad 1175037 1219179 1264439 1310831) (quad 1358370 1407070 1456945 1508010)) (n (quad 1560279 1613766 1668486 1724453) (quad 1781681 1840185 1899979 1961077))) (n (n (quad 2023494 2087244 2152341 2218800) (quad 2286635 2355860 2426490 2498539)) (n (quad 2572021 2646951 2723343 2801211) (quad 2880570 2961434 3043817 3127734)))))) (n (n (n (n (n (quad 3213199 3300226 3388829 3479021) (quad 3570815 3664224 3759260 3855935)) (n (quad 3954261 4054249 4155910 4259255) (quad 4364294 4471037 4579494 4689674))) (n (n (quad 4801586 4915239 5030641 5147800) (quad 5266724 5387420 5509895 5634156)) (n (quad 5760209 5888060 6017715 6149179) (quad 6282457 6417554 6554474 6693221)))) (n (n (n (quad 6833799 6976211 7120460 7266549) (quad 7414480 7564255 7715876 7869344)) (n (quad 8024660 8181825 8340839 8501702) (quad 8664414 8828975 8995385 9163644))) (quadraticTree 4 9333752 171957 1849))) (quadraticTree 6 12306944 201541 1849))) (quadraticTree 8 28933152 319877 1849)) (quadraticTree 9 171173024 793221 1849))
theorem rank_eq_84_46 : buildWUTables 84 46 = (baseRank_84_46, tailRank_84_46) := by
  decide +kernel
private theorem baseStats_84_46 : tailBase 84 46 = (77658, 4568879, 3766714, 291126899) := by decide +kernel
private theorem plateStats_84_46 : tailPlate 84 46 = (1849, 103243) := by decide +kernel
theorem groupStats_279_84_46 : statsWU 279 84 46 = (440062, 70345205, 24002342, 13389675873) :=
  statsWU_of_cached (by decide) baseStats_84_46 plateStats_84_46 (by decide +kernel)
theorem groupStats_280_84_46 : statsWU 280 84 46 = (441911, 70862925, 24105585, 13534637473) :=
  statsWU_of_cached (by decide) baseStats_84_46 plateStats_84_46 (by decide +kernel)
theorem groupStats_281_84_46 : statsWU 281 84 46 = (443760, 71382494, 24208828, 13680636362) :=
  statsWU_of_cached (by decide) baseStats_84_46 plateStats_84_46 (by decide +kernel)
theorem groupStats_282_84_46 : statsWU 282 84 46 = (445609, 71903912, 24312071, 13827676238) :=
  statsWU_of_cached (by decide) baseStats_84_46 plateStats_84_46 (by decide +kernel)
theorem groupStats_283_84_46 : statsWU 283 84 46 = (447458, 72427179, 24415314, 13975760799) :=
  statsWU_of_cached (by decide) baseStats_84_46 plateStats_84_46 (by decide +kernel)
theorem groupStats_284_84_46 : statsWU 284 84 46 = (449307, 72952295, 24518557, 14124893743) :=
  statsWU_of_cached (by decide) baseStats_84_46 plateStats_84_46 (by decide +kernel)
theorem groupStats_285_84_46 : statsWU 285 84 46 = (451156, 73479260, 24621800, 14275078768) :=
  statsWU_of_cached (by decide) baseStats_84_46 plateStats_84_46 (by decide +kernel)

def baseRank_101_48 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2645 5337 8080) (quad 13460 18935 24506 32706)) (n (quad 41044 49522 60617 71891) (quad 83346 97403 111677 126170))) (n (n (quad 143247 160576 178159 198305) (quad 218735 239451 262706 286274)) (n (quad 310157 336552 363286 390361) (quad 419918 449837 480120 512852)))) (n (n (n (quad 545966 579464 615375 651685) (quad 688396 727481 766979 806892)) (n (quad 849137 891806 934901 980283) (quad 1026097 1072345 1120832 1169756))) (n (n (quad 1219119 1270670 1322661 1375094) (quad 1429664 1484675 1540132 1597672)) (n (quad 1655656 1714086 1774548 1835452) (quad 1896806 1960136 2023911 2088135))))) (n (n (n (n (quad 2154284 2220876 2287921 2356835) (quad 2426195 2496007 2567637 2639711)) (n (quad 2712241 2786533 2861272 2936466) (quad 3013371 3090721 3168530 3247994))) (n (n (quad 3327906 3408276 3490250 3572670) (quad 3655552 3739982 3824861 3910201)) (n (quad 3997038 4084322 4172071 4261261) (quad 4350901 4441005 4532499 4624441)))) (n (n (n (quad 4716851 4810595 4904790 4999452) (quad 5095397 5191791 5288656 5386748)) (n (quad 5485292 5584306 5684496 5785136) (quad 5886250 5988484 6091171 6194331))) (n (n (quad 6298560 6403240 6508397 6614567) (quad 6721191 6828291 6936353 7044867)) (n (quad 7153861 7263761 7374116 7484950) (quad 7596639 7708781 7821406 7934830)))))) (n (n (n (n (n (quad 8048710 8163072 8278182 8393746) (quad 8509796 8626538 8743737 8861421)) (n (quad 8979746 9098526 9217795 9337649) (quad 9457961 9578761 9700095 9821885))) (n (n (quad 9944167 10066927 10190146 10313856) (quad 10437993 10562588 10687624 10813086)) (n (quad 10938956 11065267 11191954 11319049) (quad 11446536 11574399 11702622 11831190)))) (n (n (n (quad 11960088 12089301 12218815 12348616) (quad 12478690 12609024 12739605 12870420)) (n (quad 13001457 13132704 13264149 13395781) (quad 13527589 13659562 13791690 13923963))) (n (n (quad 14056371 14188905 14321556 14454315) (quad 14587174 14720125 14853160 14986272)) (n (quad 15119454 15252699 15386001 15519354) (quad 15652752 15786190 15919663 16053166))))) (n (n (n (n (quad 16186695 16320246 16453815 16587399) (quad 16720995 16854600 16988212 17121829)) (n (quad 17255449 17389071 17522694 17656317) (quad 17789940 17923563 18057186 18190809))) (quadraticTree 4 18324432 133623 0)) (quadraticTree 5 20462400 133623 0)))) (quadraticTree 8 24738336 133623 0)) (quadraticTree 9 58945824 133623 0))
def tailRank_101_48 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105263 113523) (quad 122257 131483 141216 151475)) (n (quad 162275 173635 185570 198100) (quad 211239 225007 239419 254494))))) (n (n (n (n (quad 270247 286698 303861 321756) (quad 340398 359806 379995 400985)) (n (quad 422790 445430 468920 493279) (quad 518522 544669 571734 599737))) (n (n (quad 628693 658621 689536 721458) (quad 754401 788385 823425 859540)) (n (quad 896745 935060 974499 1015082) (quad 1056824 1099744 1143857 1189183)))) (n (n (n (quad 1235736 1283536 1332598 1382941) (quad 1434580 1487535 1541820 1597455)) (n (quad 1654455 1712839 1772622 1833824) (quad 1896459 1960547 2026103 2093146))) (n (n (quad 2161691 2231758 2303361 2376520) (quad 2451250 2527570 2605495 2685045)) (n (quad 2766234 2849082 2933604 3019819) (quad 3107742 3197393 3288786 3381941)))))) (n (n (n (n (n (quad 3476873 3573601 3672140 3772510) (quad 3874725 3978805 4084765 4192624)) (n (quad 4302397 4414104 4527759 4643382) (quad 4760988 4880596 5002221 5125883))) (n (n (quad 5251596 5379380 5509250 5641225) (quad 5775320 5911554 6049942 6190502)) (n (quad 6333250 6478203 6625377 6774789) (quad 6926455 7080391 7236613 7395136)))) (n (n (n (quad 7555975 7719145 7884660 8052534) (quad 8222781 8395414 8570446 8747890)) (n (quad 8927758 9110062 9294814 9482025) (quad 9671706 9863868 10058521 10255675))) (n (n (quad 10455340 10657525 10862239 11069491) (quad 11279289 11491641 11706555 11924038)) (n (quad 12144097 12366739 12591970 12819796) (quad 13050223 13283256 13518900 13757160))))) (n (n (n (n (quad 13998040 14241544 14487676 14736439) (quad 14987836 15241870 15498543 15757857)) (n (quad 16019814 16284415 16551661 16821553) (quad 17094091 17369275 17647105 17927581))) (quadraticTree 4 18210703 285768 2646)) (quadraticTree 5 23100511 328104 2646)))) (quadraticTree 8 34912255 412776 2646)) (quadraticTree 9 226948351 1090152 2646))
theorem rank_eq_101_48 : buildWUTables 101 48 = (baseRank_101_48, tailRank_101_48) := by
  decide +kernel
private theorem baseStats_101_48 : tailBase 101 48 = (133623, 9469152, 7793156, 726437250) := by decide +kernel
private theorem plateStats_101_48 : tailPlate 101 48 = (2646, 177527) := by decide +kernel
theorem groupStats_259_101_48 : statsWU 259 101 48 = (554337, 85197672, 36019949, 15243875010) :=
  statsWU_of_cached (by decide) baseStats_101_48 plateStats_101_48 (by decide +kernel)
theorem groupStats_309_101_48 : statsWU 309 101 48 = (686637, 122837022, 44896299, 25979821560) :=
  statsWU_of_cached (by decide) baseStats_101_48 plateStats_101_48 (by decide +kernel)

def baseRank_102_51 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2703 5456 8258) (quad 13759 19357 25050 33435)) (n (quad 41961 50625 61971 73499) (quad 85205 99580 114175 128985))) (n (n (quad 146448 164166 182133 202734) (quad 223622 244790 268570 292666)) (n (quad 317070 344061 371394 399060) (quad 429285 459875 490820 524293)))) (n (n (n (quad 558151 592383 629109 666237) (quad 703755 743730 784121 824915)) (n (quad 868126 911764 955815 1002240) (quad 1049100 1096380 1145988 1196036))) (n (n (quad 1246508 1299259 1352452 1406070) (quad 1461915 1518202 1574914 1633801)) (n (quad 1693130 1752884 1814761 1877080) (quad 1939824 2004639 2069896 2135578))))) (n (n (n (n (quad 2203279 2271422 2339990 2410525) (quad 2481502 2552904 2626221 2699980)) (n (quad 2774164 2850211 2926700 3003614) (quad 3082339 3161506 3241098 3322449))) (n (n (quad 3404242 3486460 3570385 3654752) (quad 3739544 3825991 3912880 4000194)) (n (quad 4089111 4178470 4268254 4359589) (quad 4451366 4543568 4637269 4731412)))) (n (n (n (quad 4825980 4921995 5018452 5115334) (quad 5213611 5312330 5411474 5511961)) (n (quad 5612890 5714244 5816889 5919976) (quad 6023488 6128239 6233432 6339050))) (n (n (quad 6445855 6553102 6660774 6769581) (quad 6878830 6988504 7099261 7210460)) (n (quad 7322084 7434739 7547836 7661358) (quad 7775859 7890802 8006170 8122465)))))) (n (n (n (n (n (quad 8239202 8356364 8474401 8592880) (quad 8711784 8831511 8951680 9072274)) (n (quad 9193639 9315446 9437678 9560629) (quad 9684022 9807840 9932325 10057252))) (n (n (quad 10182604 10308571 10434980 10561814) (quad 10689211 10817050 10945314 11074089)) (n (quad 11203306 11332948 11463049 11593592) (quad 11724560 11855936 11987704 12119848)))) (n (n (n (quad 12252352 12385201 12518380 12651874) (quad 12785669 12919751 13054106 13188721)) (n (quad 13323583 13458679 13593997 13729525) (quad 13865251 14001164 14137253 14273507))) (n (n (quad 14409916 14546470 14683159 14819974) (quad 14956906 15093946 15231086 15368318)) (n (quad 15505634 15643027 15780490 15918016) (quad 16055599 16193233 16330912 16468631))))) (n (n (n (n (quad 16606385 16744169 16881979 17019811) (quad 17157661 17295526 17433403 17571289)) (n (quad 17709182 17847080 17984981 18122884) (quad 18260788 18398692 18536596 18674500))) (quadraticTree 4 18812404 137904 0)) (quadraticTree 5 21018868 137904 0)))) (quadraticTree 8 25431796 137904 0)) (quadraticTree 9 60735220 137904 0))
def tailRank_102_51 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131498 141242 151515)) (n (quad 162334 173716 185679 198240) (quad 211416 225225 239684 254810))))) (n (n (n (n (quad 270621 287134 304366 322335) (quad 341058 360552 380835 401924)) (n (quad 423836 446589 470200 494686) (quad 520065 546354 573570 601731))) (n (n (quad 630854 660956 692055 724168) (quad 757312 791505 826764 863106)) (n (quad 900549 939110 978806 1019655) (quad 1061674 1104880 1149291 1194924)))) (n (n (n (quad 1241796 1289925 1339328 1390022) (quad 1442025 1495354 1550026 1606059)) (n (quad 1663470 1722276 1782495 1844144) (quad 1907240 1971801 2037844 2105386))) (n (n (quad 2174445 2245038 2317182 2390895) (quad 2466194 2543096 2621619 2701780)) (n (quad 2783596 2867085 2952264 3039150) (quad 3127761 3218114 3310226 3404115)))))) (n (n (n (n (n (quad 3499798 3597292 3696615 3797784) (quad 3900816 4005729 4112540 4221266)) (n (quad 4331925 4444534 4559110 4675671) (quad 4794234 4914816 5037435 5162108))) (n (n (quad 5288852 5417685 5548624 5681686) (quad 5816889 5954250 6093786 6235515)) (n (quad 6379454 6525620 6674031 6824704) (quad 6977656 7132904 7290464 7450352)))) (n (n (n (quad 7612584 7777175 7944140 8113494) (quad 8285251 8459425 8636030 8815079)) (n (quad 8996585 9180561 9367019 9555971) (quad 9747429 9941404 10137907 10336949))) (n (n (quad 10538540 10742690 10949409 11158706) (quad 11370590 11585070 11802154 12021850)) (n (quad 12244166 12469109 12696686 12926904) (quad 13159769 13395287 13633464 13874305))))) (n (n (n (n (quad 14117815 14363999 14612861 14864405) (quad 15118635 15375554 15635165 15897471)) (n (quad 16162474 16430176 16700579 16973684) (quad 17249492 17528004 17809220 18093140))) (quadraticTree 4 18379764 289328 2704)) (quadraticTree 5 23333492 332592 2704)))) (quadraticTree 8 35317620 419120 2704)) (quadraticTree 9 230870900 1111344 2704))
theorem rank_eq_102_51 : buildWUTables 102 51 = (baseRank_102_51, tailRank_102_51) := by
  decide +kernel
private theorem baseStats_102_51 : tailBase 102 51 = (137904, 9871628, 8136778, 764896028) := by decide +kernel
private theorem plateStats_102_51 : tailPlate 102 51 = (2704, 183430) := by decide +kernel
theorem groupStats_295_102_51 : statsWU 295 102 51 = (662480, 113999964, 43722198, 23079572204) :=
  statsWU_of_cached (by decide) baseStats_102_51 plateStats_102_51 (by decide +kernel)
theorem groupStats_303_102_51 : statsWU 303 102 51 = (684112, 120478748, 45189638, 25020081580) :=
  statsWU_of_cached (by decide) baseStats_102_51 plateStats_102_51 (by decide +kernel)
theorem groupStats_304_102_51 : statsWU 304 102 51 = (686816, 121300764, 45373068, 25269974444) :=
  statsWU_of_cached (by decide) baseStats_102_51 plateStats_102_51 (by decide +kernel)

def baseRank_120_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3704 7463 11284) (quad 18798 26426 34169 45597)) (n (quad 57190 68953 84386 100036) (quad 115905 135429 155217 175272))) (n (n (quad 198963 222963 247275 275201) (quad 303478 332109 364329 396939)) (n (quad 429942 466506 503496 540915) (quad 581864 623272 665142 710508)))) (n (n (n (quad 756363 802710 852516 902838) (quad 953679 1007939 1062739 1118082)) (n (quad 1176801 1236081 1295925 1359099) (quad 1422852 1487187 1554803 1623013))) (n (n (quad 1691820 1763856 1836498 1909749) (quad 1986174 2063214 2140872 2221646)) (n (quad 2303041 2385060 2470135 2555835) (quad 2642165 2731489 2821443 2912030))))) (n (n (n (n (quad 3005551 3099703 3194494 3292154) (quad 3390450 3489385 3591129 3693507)) (n (quad 3796530 3902294 4008697 4115743) (quad 4225470 4335833 4446845 4560470))) (n (n (quad 4674736 4789649 4907115 5025219) (quad 5143976 5265218 5387103 5509639)) (n (quad 5634600 5760201 5886459 6015074) (quad 6144334 6274249 6406461 6539315)))) (n (n (n (quad 6672830 6808574 6944965 7082015) (quad 7221234 7361097 7501625 7644254)) (n (quad 7787532 7931473 8077455 8224083) (quad 8371380 8520650 8670571 8821159))) (n (n (quad 8973660 9126809 9280631 9436298) (quad 9592618 9749609 9908385 10067811)) (n (quad 10227914 10389734 10552209 10715359) (quad 10880166 11045625 11211765 11379494)))))) (n (n (n (n (n (quad 11547880 11716945 11887539 12058787) (quad 12230720 12404114 12578167 12752903)) (n (quad 12929040 13105833 13283315 13462130) (quad 13641606 13821769 14003205 14185299))) (n (n (quad 14368086 14552078 14736733 14922079) (quad 15108570 15295721 15483569 15672494)) (n (quad 15862084 16052369 16243671 16435635) (quad 16628300 16821914 17016195 17211175)))) (n (n (n (quad 17407044 17603577 17800815 17998874) (quad 18197602 18397033 18597225 18798083)) (n (quad 18999650 19201910 19404841 19608479) (quad 19812750 20017690 20223278 20429497))) (n (n (quad 20636326 20843802 21051850 21260507) (quad 21469753 21679570 21889938 22100895)) (n (quad 22312365 22524386 22736939 22950005) (quad 23163566 23377604 23592101 23807040))))) (n (n (n (n (quad 24022404 24238176 24454340 24670880) (quad 24887780 25105025 25322600 25540490)) (n (quad 25758681 25977159 26195910 26414921) (quad 26634179 26853671 27073385 27293309))) (n (n (quad 27513431 27733740 27954225 28174875) (quad 28395680 28616630 28837715 29058926)) (n (quad 29280254 29501690 29723226 29944854) (quad 30166566 30388355 30610214 30832136)))) (n (n (n (quad 31054115 31276145 31498220 31720335) (quad 31942485 32164665 32386871 32609099)) (n (quad 32831345 33053606 33275879 33498161) (quad 33720450 33942744 34165041 34387340))) (quadraticTree 4 34609640 222300 0))))) (quadraticTree 8 38166440 222300 0)) (quadraticTree 9 95075240 222300 0))
def tailRank_120_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185744 198342) (quad 211567 225440 239979 255205))))) (n (n (n (n (quad 271136 287794 305196 323365) (quad 342318 362078 382662 404094)) (n (quad 426390 449575 473665 498684) (quad 524649 551584 579505 608437))) (n (n (quad 638396 669406 701484 734654) (quad 768932 804343 840903 878636)) (n (quad 917559 957696 999063 1041685) (quad 1085578 1130766 1177266 1225102)))) (n (n (n (quad 1274290 1324855 1376813 1430188) (quad 1484997 1541264 1599005 1658245)) (n (quad 1719000 1781294 1845144 1910574) (quad 1977600 2046247 2116531 2188476))) (n (n (quad 2262099 2337424 2414467 2493253) (quad 2573798 2656126 2740254 2826206)) (n (quad 2913998 3003655 3095193 3188636) (quad 3284001 3381312 3480585 3581845)))))) (n (n (n (n (n (quad 3685108 3790398 3897732 4007134) (quad 4118620 4232215 4347935 4465804)) (n (quad 4585839 4708064 4832495 4959157) (quad 5088066 5219246 5352714 5488494))) (n (n (quad 5626602 5767063 5909893 6055116) (quad 6202749 6352816 6505333 6660325)) (n (quad 6817808 6977806 7140336 7305422) (quad 7473080 7643335 7816203 7991708)))) (n (n (n (quad 8169867 8350704 8534235 8720485) (quad 8909470 9101214 9295734 9493054)) (n (quad 9693190 9896167 10102001 10310716) (quad 10522329 10736863 10954335 11174768))) (n (n (quad 11398179 11624590 11854019 12086487) (quad 12322012 12560615 12802314 13047129)) (n (quad 13295079 13546183 13800460 14057929) (quad 14318608 14582515 14849668 15120084))))) (n (n (n (n (quad 15393780 15670773 15951079 16234714) (quad 16521694 16812034 17105749 17402854)) (n (quad 17703363 18007290 18314649 18625453) (quad 18939715 19257448 19578664 19903375))) (n (n (quad 20231593 20563329 20898594 21237399) (quad 21579754 21925669 22275154 22628218)) (n (quad 22984870 23345119 23708973 24076440) (quad 24447528 24822244 25200595 25582588)))) (n (n (n (quad 25968229 26357524 26750479 27147099) (quad 27547389 27951354 28358998 28770325)) (n (quad 29185339 29604043 30026440 30452533) (quad 30882324 31315815 31753008 32193904))) (quadraticTree 4 32638504 448305 3705))))) (quadraticTree 8 40255984 507585 3705)) (quadraticTree 9 291128944 1456065 3705))
theorem rank_eq_120_56 : buildWUTables 120 56 = (baseRank_120_56, tailRank_120_56) := by
  decide +kernel
private theorem baseStats_120_56 : tailBase 120 56 = (222300, 18742360, 15404060, 1710084740) := by decide +kernel
private theorem plateStats_120_56 : tailPlate 120 56 = (3705, 295184) := by decide +kernel
theorem groupStats_383_120_56 : statsWU 383 120 56 = (1200420, 264739540, 93332636, 69259214960) :=
  statsWU_of_cached (by decide) baseStats_120_56 plateStats_120_56 (by decide +kernel)

end Koala7000.Anchor25QCert
