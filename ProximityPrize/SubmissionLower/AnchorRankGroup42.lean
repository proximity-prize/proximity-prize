import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_42_21 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 483 986 1508) (quad 2509 3547 4620 6165)) (n (quad 7761 9405 11511 13679) (quad 15905 18580 21325 24135))) (n (n (quad 27378 30696 34083 37884) (quad 41762 45710 50050 54467)) (n (quad 58954 63811 68745 73749) (quad 79101 84530 90029 95854)))) (n (n (n (quad 101756 107728 114004 120357) (quad 126780 133485 140267 147119)) (n (quad 154231 161420 168679 176176) (quad 183750 191394 199254 207191))) (n (n (quad 215198 223399 231677 240025) (quad 248545 257142 265809 274626)) (n (quad 283520 292484 301576 310745) (quad 319984 329329 338751 348243))))) (n (n (n (n (quad 357819 367472 377195 386981) (quad 396824 406718 416657 426636)) (n (quad 436650 446694 456764 466856) (quad 476966 487091 497228 507374))) (n (n (quad 517527 527685 537846 548009) (quad 558173 568337 578501 588665)) (n (quad 598829 608993 619157 629321) (quad 639485 649649 659813 669977)))) (quadraticTree 5 680141 10164 0))) (quadraticTree 7 1005389 10164 0)) (quadraticTree 8 2306381 10164 0)) (quadraticTree 9 4908365 10164 0))
def tailRank_42_21 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5813)) (n (quad 6782 7865 9069 10401) (quad 11869 13480 15241 17160)))) (n (n (n (quad 19244 21500 23936 26559) (quad 29376 32395 35623 39067)) (n (quad 42735 46634 50771 55154) (quad 59790 64686 69850 75289))) (n (n (quad 81010 87021 93329 99941) (quad 106865 114108 121677 129580)) (n (quad 137824 146416 155364 164675) (quad 174356 184415 194859 205695))))) (n (n (n (n (quad 216931 228574 240631 253109) (quad 266014 279352 293129 307350)) (n (quad 322020 337144 352726 368770) (quad 385280 402259 419710 437636))) (n (n (quad 456039 474921 494284 514129) (quad 534457 555269 576565 598345)) (n (quad 620609 643357 666589 690305) (quad 714505 739189 764357 790009)))) (quadraticTree 5 816145 26620 484))) (quadraticTree 7 1908049 42108 484)) (quadraticTree 8 11231825 104060 484)) (quadraticTree 9 53668945 227964 484))
theorem rank_eq_42_21 : buildWUTables 42 21 = (baseRank_42_21, tailRank_42_21) := by
  decide +kernel
private theorem baseStats_42_21 : tailBase 42 21 = (10164, 295603, 244013, 9341563) := by decide +kernel
private theorem plateStats_42_21 : tailPlate 42 21 = (484, 13475) := by decide +kernel
theorem groupStats_164_42_21 : statsWU 164 42 21 = (69696, 6427399, 1901438, 715966559) :=
  statsWU_of_cached (by decide) baseStats_42_21 plateStats_42_21 (by decide +kernel)
theorem groupStats_165_42_21 : statsWU 165 42 21 = (70180, 6507259, 1914913, 729143459) :=
  statsWU_of_cached (by decide) baseStats_42_21 plateStats_42_21 (by decide +kernel)
theorem groupStats_166_42_21 : statsWU 166 42 21 = (70664, 6587603, 1928388, 742480563) :=
  statsWU_of_cached (by decide) baseStats_42_21 plateStats_42_21 (by decide +kernel)
theorem groupStats_174_42_21 : statsWU 174 42 21 = (74536, 7247779, 2036188, 855060899) :=
  statsWU_of_cached (by decide) baseStats_42_21 plateStats_42_21 (by decide +kernel)
theorem groupStats_175_42_21 : statsWU 175 42 21 = (75020, 7332479, 2049663, 869883399) :=
  statsWU_of_cached (by decide) baseStats_42_21 plateStats_42_21 (by decide +kernel)
theorem groupStats_176_42_21 : statsWU 176 42 21 = (75504, 7417663, 2063138, 884875783) :=
  statsWU_of_cached (by decide) baseStats_42_21 plateStats_42_21 (by decide +kernel)
theorem groupStats_177_42_21 : statsWU 177 42 21 = (75988, 7503331, 2076613, 900039019) :=
  statsWU_of_cached (by decide) baseStats_42_21 plateStats_42_21 (by decide +kernel)
theorem groupStats_178_42_21 : statsWU 178 42 21 = (76472, 7589483, 2090088, 915374075) :=
  statsWU_of_cached (by decide) baseStats_42_21 plateStats_42_21 (by decide +kernel)
theorem groupStats_179_42_21 : statsWU 179 42 21 = (76956, 7676119, 2103563, 930881919) :=
  statsWU_of_cached (by decide) baseStats_42_21 plateStats_42_21 (by decide +kernel)

def baseRank_43_24 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 505 1030 1575) (quad 2621 3704 4824 6438)) (n (quad 8103 9819 12019 14281) (quad 16605 19400 22265 25200))) (n (n (quad 28590 32055 35595 39571) (quad 43624 47754 52298 56919)) (n (quad 61617 66707 71873 77117) (quad 82730 88419 94186 100300)))) (n (n (n (quad 106489 112757 119349 126016) (quad 132762 139810 146932 154134)) (n (quad 161615 169170 176805 184697) (quad 192662 200708 208988 217341))) (n (n (quad 225775 234421 243139 251939) (quad 260928 269989 279132 288442)) (n (quad 297823 307287 316895 326574) (quad 336336 346220 356174 366212))))) (n (n (n (n (quad 376349 386556 396847 407215) (quad 417653 428154 438712 449321)) (n (quad 459975 470669 481398 492157) (quad 502942 513749 524574 535414))) (n (n (quad 546266 557127 567995 578868) (quad 589744 600622 611501 622380)) (n (quad 633259 644138 655017 665896) (quad 676775 687654 698533 709412)))) (quadraticTree 5 720291 10879 0))) (quadraticTree 7 1068419 10879 0)) (quadraticTree 8 2460931 10879 0)) (quadraticTree 9 5245955 10879 0))
def tailRank_43_24 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5813)) (n (quad 6783 7867 9073 10408) (quad 11880 13496 15264 17191)))) (n (n (n (quad 19285 21553 24003 26642) (quad 29478 32518 35770 39241)) (n (quad 42939 46871 51045 55468) (quad 60148 65092 70308 75803))) (n (n (quad 81585 87661 94039 100726) (quad 107730 115058 122718 130717)) (n (quad 139063 147763 156825 166256) (quad 176064 186256 196840 207823))))) (n (n (n (n (quad 219213 231017 243243 255898) (quad 268989 282523 296506 310944)) (n (quad 325843 341208 357044 373356) (quad 390148 407424 425188 443443))) (n (n (quad 462192 481438 501183 521429) (quad 542178 563431 585189 607453)) (n (quad 630223 653499 677281 701569) (quad 726363 751663 777469 803781)))) (quadraticTree 5 830599 27324 506))) (quadraticTree 7 1955943 43516 506)) (quadraticTree 8 11638759 108284 506)) (quadraticTree 9 55875303 237820 506))
theorem rank_eq_43_24 : buildWUTables 43 24 = (baseRank_43_24, tailRank_43_24) := by
  decide +kernel
private theorem baseStats_43_24 : tailBase 43 24 = (10879, 324093, 267421, 10489633) := by decide +kernel
private theorem plateStats_43_24 : tailPlate 43 24 = (506, 14421) := by decide +kernel
theorem groupStats_179_43_24 : statsWU 179 43 24 = (80201, 8018835, 2243098, 973025603) :=
  statsWU_of_cached (by decide) baseStats_43_24 plateStats_43_24 (by decide +kernel)
theorem groupStats_180_43_24 : statsWU 180 43 24 = (80707, 8109915, 2257519, 989420003) :=
  statsWU_of_cached (by decide) baseStats_43_24 plateStats_43_24 (by decide +kernel)

def baseRank_61_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 989 2006 3053) (quad 5083 7168 9309 12425)) (n (quad 15620 18894 23132 27470) (quad 31907 37294 42799 48420))) (n (n (quad 54974 61661 68478 76208) (quad 84083 92099 101005 110065)) (n (quad 119274 129347 139580 149967) (quad 161189 172574 184115 196460)))) (n (n (n (quad 208969 221636 235074 248678) (quad 262439 276940 291606 306431)) (n (quad 321962 337660 353516 370047) (quad 386744 403601 421099 438765))) (n (n (quad 456590 475025 493627 512390) (quad 531729 551237 570905 591118)) (n (quad 611499 632042 653096 674320) (quad 695705 717570 739604 761801))))) (n (n (n (n (quad 784444 807258 830234 853625) (quad 877186 900911 925017 949295)) (n (quad 973736 998527 1023489 1048616) (quad 1074059 1099675 1125455 1151520))) (n (n (quad 1177757 1204160 1230814 1257642) (quad 1284635 1311848 1339234 1366787)) (n (quad 1394526 1422440 1450520 1478755) (quad 1507165 1535710 1564410 1593255)))) (n (n (n (quad 1622235 1651341 1680564 1709895) (quad 1739326 1768849 1798456 1828140)) (n (quad 1857894 1887711 1917585 1947510) (quad 1977480 2007490 2037535 2067610))) (n (n (quad 2097711 2127834 2157975 2188131) (quad 2218299 2248476 2278660 2308849)) (n (quad 2339041 2369235 2399430 2429625) (quad 2459820 2490015 2520210 2550405)))))) (quadraticTree 7 2580600 30195 0)) (quadraticTree 8 6445560 30195 0)) (quadraticTree 9 14175480 30195 0))
def tailRank_61_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17390)))) (n (n (n (quad 19566 21937 24515 27309) (quad 30331 33590 37098 40864)) (n (quad 44900 49215 53821 58727) (quad 63945 69484 75356 81570))) (n (n (quad 88138 95069 102375 110065) (quad 118151 126642 135550 144884)) (n (quad 154656 164875 175553 186699) (quad 198325 210440 223056 236182))))) (n (n (n (n (quad 249830 264009 278731 294005) (quad 309843 326254 343250 360840)) (n (quad 379036 397847 417285 437359) (quad 458081 479460 501508 524234))) (n (n (quad 547650 571765 596591 622137) (quad 648415 675434 703206 731740)) (n (quad 761048 791139 822025 853715) (quad 886220 919550 953715 988725)))) (n (n (n (quad 1024590 1061319 1098921 1137405) (quad 1176779 1217051 1258229 1300320)) (n (quad 1343331 1387269 1432140 1477950) (quad 1524705 1572410 1621070 1670690))) (n (n (quad 1721274 1772826 1825350 1878849) (quad 1933326 1988784 2045225 2102651)) (n (quad 2161064 2220465 2280855 2342235) (quad 2404605 2467965 2532315 2597655)))))) (quadraticTree 7 2663985 67320 990)) (quadraticTree 8 19327665 194040 990)) (quadraticTree 9 101315505 447480 990))
theorem rank_eq_61_29 : buildWUTables 61 29 = (baseRank_61_29, tailRank_61_29) := by
  decide +kernel
private theorem baseStats_61_29 : tailBase 61 29 = (30195, 1284360, 1057750, 59246550) := by decide +kernel
private theorem plateStats_61_29 : tailPlate 61 29 = (990, 40055) := by decide +kernel
theorem groupStats_141_61_29 : statsWU 141 61 29 = (110385, 9383550, 4302205, 921101940) :=
  statsWU_of_cached (by decide) baseStats_61_29 plateStats_61_29 (by decide +kernel)
theorem groupStats_142_61_29 : statsWU 142 61 29 = (111375, 9524130, 4342260, 941064300) :=
  statsWU_of_cached (by decide) baseStats_61_29 plateStats_61_29 (by decide +kernel)
theorem groupStats_143_61_29 : statsWU 143 61 29 = (112365, 9665700, 4382315, 961308810) :=
  statsWU_of_cached (by decide) baseStats_61_29 plateStats_61_29 (by decide +kernel)
theorem groupStats_144_61_29 : statsWU 144 61 29 = (113355, 9808260, 4422370, 981837450) :=
  statsWU_of_cached (by decide) baseStats_61_29 plateStats_61_29 (by decide +kernel)
theorem groupStats_145_61_29 : statsWU 145 61 29 = (114345, 9951810, 4462425, 1002652200) :=
  statsWU_of_cached (by decide) baseStats_61_29 plateStats_61_29 (by decide +kernel)
theorem groupStats_183_61_29 : statsWU 183 61 29 = (151965, 16140300, 5984515, 2025182610) :=
  statsWU_of_cached (by decide) baseStats_61_29 plateStats_61_29 (by decide +kernel)
theorem groupStats_184_61_29 : statsWU 184 61 29 = (152955, 16322460, 6024570, 2058700050) :=
  statsWU_of_cached (by decide) baseStats_61_29 plateStats_61_29 (by decide +kernel)
theorem groupStats_205_61_29 : statsWU 205 61 29 = (173745, 20376510, 6865725, 2850002100) :=
  statsWU_of_cached (by decide) baseStats_61_29 plateStats_61_29 (by decide +kernel)
theorem groupStats_206_61_29 : statsWU 206 61 29 = (174735, 20580450, 6905780, 2892013740) :=
  statsWU_of_cached (by decide) baseStats_61_29 plateStats_61_29 (by decide +kernel)
theorem groupStats_207_61_29 : statsWU 207 61 29 = (175725, 20785380, 6945835, 2934434250) :=
  statsWU_of_cached (by decide) baseStats_61_29 plateStats_61_29 (by decide +kernel)

def baseRank_62_32 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1023 2076 3158) (quad 5259 7417 9630 12855)) (n (quad 16161 19545 23931 28419) (quad 33005 38580 44275 50085))) (n (n (quad 56868 63786 70833 78834) (quad 86982 95270 104490 113866)) (n (quad 123390 133821 144414 155160) (quad 166785 178575 190520 203313)))) (n (n (n (quad 216271 229384 243313 257407) (quad 271656 286689 301887 317240)) (n (quad 333345 349615 366040 383185) (quad 400495 417960 436113 454431))) (n (n (quad 472904 492033 511327 530776) (quad 550849 571087 591480 612465)) (n (quad 633615 654920 676785 698815) (quad 721000 743713 766591 789624))))) (n (n (n (n (quad 813153 836847 860696 885009) (quad 909487 934120 959185 984415)) (n (quad 1009800 1035585 1061535 1087640) (quad 1114113 1140751 1167544 1194673))) (n (n (quad 1221967 1249416 1277169 1305087) (quad 1333160 1361505 1390015 1418680)) (n (quad 1447585 1476655 1505880 1535313) (quad 1564911 1594664 1624593 1654687)))) (n (n (n (quad 1684936 1715330 1745859 1776514) (quad 1807286 1838166 1869146 1900218)) (n (quad 1931374 1962607 1993910 2025276) (quad 2056699 2088173 2119692 2151251))) (n (n (quad 2182845 2214469 2246119 2277791) (quad 2309481 2341186 2372903 2404629)) (n (quad 2436362 2468100 2499841 2531584) (quad 2563328 2595072 2626816 2658560)))))) (quadraticTree 7 2690304 31744 0)) (quadraticTree 8 6753536 31744 0)) (quadraticTree 9 14880000 31744 0))
def tailRank_62_32 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21944 24527 27329) (quad 30360 33631 37153 40936)) (n (quad 44991 49329 53960 58895) (quad 64145 69720 75631 81889))) (n (n (quad 88504 95487 102849 110600) (quad 118751 127313 136296 145711)) (n (quad 155569 165880 176655 187905) (quad 199640 211871 224609 237864))))) (n (n (n (n (quad 251647 265969 280840 296271) (quad 312273 328856 346031 363809)) (n (quad 382200 401215 420865 441160) (quad 462111 483729 506024 529007))) (n (n (quad 552689 577080 602191 628033) (quad 654616 681951 710049 738920)) (n (quad 768575 799025 830280 862351) (quad 895249 928984 963567 999009)))) (n (n (n (quad 1035320 1072510 1110589 1149566) (quad 1189450 1230250 1271974 1314630)) (n (quad 1358226 1402769 1448266 1494724) (quad 1542149 1590547 1639924 1690285))) (n (n (quad 1741635 1793979 1847321 1901665) (quad 1957015 2013374 2070745 2129131)) (n (quad 2188534 2248956 2310399 2372864) (quad 2436352 2500864 2566400 2632960)))))) (quadraticTree 7 2700544 68608 1024)) (quadraticTree 8 19805440 199680 1024)) (quadraticTree 9 104346880 461824 1024))
theorem rank_eq_62_32 : buildWUTables 62 32 = (baseRank_62_32, tailRank_62_32) := by
  decide +kernel
private theorem baseStats_62_32 : tailBase 62 32 = (31744, 1372928, 1132368, 64384768) := by decide +kernel
private theorem plateStats_62_32 : tailPlate 62 32 = (1024, 42160) := by decide +kernel
theorem groupStats_242_62_32 : statsWU 242 62 32 = (217088, 29545216, 8763328, 4852561664) :=
  statsWU_of_cached (by decide) baseStats_62_32 plateStats_62_32 (by decide +kernel)
theorem groupStats_245_62_32 : statsWU 245 62 32 = (220160, 30294784, 8889808, 5035458304) :=
  statsWU_of_cached (by decide) baseStats_62_32 plateStats_62_32 (by decide +kernel)
theorem groupStats_246_62_32 : statsWU 246 62 32 = (221184, 30546688, 8931968, 5097426688) :=
  statsWU_of_cached (by decide) baseStats_62_32 plateStats_62_32 (by decide +kernel)
theorem groupStats_247_62_32 : statsWU 247 62 32 = (222208, 30799616, 8974128, 5159899904) :=
  statsWU_of_cached (by decide) baseStats_62_32 plateStats_62_32 (by decide +kernel)

def baseRank_63_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1055 2140 3255) (quad 5421 7644 9924 13248)) (n (quad 16653 20139 24659 29281) (quad 34005 39750 45615 51600))) (n (n (quad 58590 65715 72975 81221) (quad 89614 98154 107658 117318)) (n (quad 127134 137889 148806 159885) (quad 171875 184030 196350 209550)))) (n (n (n (quad 222915 236446 250824 265367) (quad 280076 295600 311288 327143)) (n (quad 343780 360581 377549 395267) (quad 413148 431197 449963 468892))) (n (n (quad 487989 507771 527715 547828) (quad 568593 589520 610616 632332)) (n (quad 654209 676256 698890 721685) (quad 744650 768170 791850 815701))))) (n (n (n (n (quad 840074 864607 889311 914505) (quad 939858 965383 991365 1017506)) (n (quad 1043819 1070557 1097453 1124522) (quad 1151983 1179602 1207394 1235546))) (n (n (quad 1263855 1292338 1321148 1350115) (quad 1379256 1408692 1438284 1468051)) (n (quad 1498080 1528265 1558625 1589215) (quad 1619960 1650881 1681999 1713272)))) (n (n (n (quad 1744721 1776335 1808104 1840018) (quad 1872067 1904242 1936534 1968934)) (n (quad 2001434 2034026 2066702 2099455) (quad 2132278 2165164 2198107 2231101))) (n (n (quad 2264140 2297219 2330333 2363477) (quad 2396647 2429839 2463049 2496274)) (n (quad 2529511 2562757 2596010 2629268) (quad 2662529 2695792 2729056 2762320)))))) (quadraticTree 7 2795584 33264 0)) (quadraticTree 8 7053376 33264 0)) (quadraticTree 9 15568960 33264 0))
def tailRank_63_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21944 24528 27331) (quad 30364 33638 37164 40952)) (n (quad 45014 49360 54001 58948) (quad 64212 69803 75733 82012))) (n (n (quad 88651 95661 103053 110837) (quad 119025 127627 136654 146117)) (n (quad 156027 166394 177230 188545) (quad 200350 212656 225474 238814))))) (n (n (n (n (quad 252688 267106 282079 297618) (quad 313734 330437 347739 365650)) (n (quad 384181 403343 423147 443603) (quad 464723 486517 508996 532171))) (n (n (quad 556053 580652 605980 632047) (quad 658864 686442 714792 743924)) (n (quad 773850 804580 836125 868496) (quad 901704 935759 970673 1006456)))) (n (n (n (quad 1043119 1080673 1119128 1158494) (quad 1198781 1239998 1282154 1325258)) (n (quad 1369318 1414342 1460338 1507313) (quad 1555274 1604228 1654181 1705139))) (n (n (quad 1757108 1810093 1864099 1919131) (quad 1975193 2032289 2090423 2149598)) (n (quad 2209817 2271083 2333398 2396764) (quad 2461183 2526656 2593184 2660768)))))) (quadraticTree 7 2729408 69696 1056)) (quadraticTree 8 20233664 204864 1056)) (quadraticTree 9 107146688 475200 1056))
theorem rank_eq_63_35 : buildWUTables 63 35 = (baseRank_63_35, tailRank_63_35) := by
  decide +kernel
private theorem baseStats_63_35 : tailBase 63 35 = (33264, 1462208, 1205776, 69689488) := by decide +kernel
private theorem plateStats_63_35 : tailPlate 63 35 = (1056, 44176) := by decide +kernel
theorem groupStats_229_63_35 : statsWU 229 63 35 = (209616, 27209600, 8583168, 4238650768) :=
  statsWU_of_cached (by decide) baseStats_63_35 plateStats_63_35 (by decide +kernel)
theorem groupStats_235_63_35 : statsWU 235 63 35 = (215952, 28682720, 8848224, 4581169648) :=
  statsWU_of_cached (by decide) baseStats_63_35 plateStats_63_35 (by decide +kernel)
theorem groupStats_236_63_35 : statsWU 236 63 35 = (217008, 28931936, 8892400, 4639984624) :=
  statsWU_of_cached (by decide) baseStats_63_35 plateStats_63_35 (by decide +kernel)
theorem groupStats_237_63_35 : statsWU 237 63 35 = (218064, 29182208, 8936576, 4699299088) :=
  statsWU_of_cached (by decide) baseStats_63_35 plateStats_63_35 (by decide +kernel)
theorem groupStats_238_63_35 : statsWU 238 63 35 = (219120, 29433536, 8980752, 4759115152) :=
  statsWU_of_cached (by decide) baseStats_63_35 plateStats_63_35 (by decide +kernel)
theorem groupStats_243_63_35 : statsWU 243 63 35 = (224400, 30706016, 9201632, 5065793392) :=
  statsWU_of_cached (by decide) baseStats_63_35 plateStats_63_35 (by decide +kernel)
theorem groupStats_244_63_35 : statsWU 244 63 35 = (225456, 30963680, 9245808, 5128663408) :=
  statsWU_of_cached (by decide) baseStats_63_35 plateStats_63_35 (by decide +kernel)
theorem groupStats_245_63_35 : statsWU 245 63 35 = (226512, 31222400, 9289984, 5192049808) :=
  statsWU_of_cached (by decide) baseStats_63_35 plateStats_63_35 (by decide +kernel)
theorem groupStats_246_63_35 : statsWU 246 63 35 = (227568, 31482176, 9334160, 5255954704) :=
  statsWU_of_cached (by decide) baseStats_63_35 plateStats_63_35 (by decide +kernel)

def baseRank_80_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1671 3378 5126) (quad 8536 12020 15579 20792)) (n (quad 26111 31539 38608 45814) (quad 53159 62130 71266 80568))) (n (n (quad 91478 102578 113868 126745) (quad 139834 153134 167997 183091)) (n (quad 198414 215273 232379 249729) (quad 268585 287701 307073 327918)))) (n (n (n (quad 349033 370413 393230 416324) (quad 439689 464452 489496 514815)) (n (quad 541491 568452 595690 624245) (quad 653086 682208 712603 743288))) (n (n (quad 774253 806451 838937 871707) (quad 905664 939913 974444 1010122)) (n (quad 1046090 1082344 1119699 1157348) (quad 1195281 1234275 1273561 1313135))))) (n (n (n (n (quad 1353724 1394609 1435780 1477926) (quad 1520366 1563096 1606755 1650712)) (n (quad 1694957 1740091 1785521 1831243) (quad 1877808 1924673 1971828 2019786))) (n (n (quad 2068042 2116592 2165899 2215508) (quad 2265409 2316027 2366945 2418159)) (n (quad 2470044 2522233 2574716 2627830) (quad 2681246 2734960 2789259 2843864)))) (n (n (n (quad 2898765 2954211 3009961 3066011) (quad 3122560 3179417 3236572 3294186)) (n (quad 3352106 3410328 3468963 3527908) (quad 3587153 3646771 3706697 3766927))) (n (n (quad 3827484 3888353 3949524 4010982) (quad 4072751 4134782 4197099 4259688)) (n (quad 4322538 4385635 4449004 4512595) (quad 4576433 4640505 4704799 4769303)))))) (n (n (n (n (n (quad 4834005 4898894 4963959 5029189) (quad 5094574 5160104 5225769 5291560)) (n (quad 5357468 5423484 5489600 5555808) (quad 5622100 5688469 5754908 5821410))) (n (n (quad 5887969 5954579 6021234 6087929) (quad 6154659 6221419 6288205 6355013)) (n (quad 6421839 6488680 6555533 6622395) (quad 6689264 6756138 6823015 6889894)))) (quadraticTree 5 6956774 66880 0)) (quadraticTree 6 9096934 66880 0))) (quadraticTree 8 13377254 66880 0)) (quadraticTree 9 30498534 66880 0))
def tailRank_80_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41040)) (n (quad 45147 49552 54269 59310) (quad 64690 70420 76516 82989))) (n (n (quad 89855 97125 104816 112938) (quad 121508 130537 140041 150031)) (n (quad 160524 171530 183066 195143) (quad 207777 220979 234766 249148))))) (n (n (n (n (quad 264142 279759 296015 312921) (quad 330494 348744 367688 387337)) (n (quad 407707 428809 450660 473270) (quad 496656 520829 545805 571595))) (n (n (quad 598216 625678 653998 683187) (quad 713261 744231 776114 808920)) (n (quad 842666 877363 913027 949669) (quad 987306 1025948 1065612 1106309)))) (n (n (n (quad 1148055 1190861 1234744 1279714) (quad 1325788 1372977 1421297 1470759)) (n (quad 1521380 1573170 1626146 1680319) (quad 1735705 1792315 1850166 1909268))) (n (n (quad 1969638 2031287 2094231 2158481) (quad 2224053 2290958 2359211 2428824)) (n (quad 2499811 2572184 2645957 2721142) (quad 2797752 2875800 2955298 3036258)))))) (n (n (n (n (n (quad 3118692 3202611 3288026 3374948) (quad 3463387 3553353 3644856 3737905)) (n (quad 3832509 3928677 4026417 4125737) (quad 4226645 4329148 4433253 4538967))) (n (n (quad 4646296 4755246 4865823 4978032) (quad 5091878 5207366 5324500 5443284)) (n (quad 5563722 5685817 5809572 5934990) (quad 6062073 6190823 6321242 6453331)))) (quadraticTree 5 6587091 135432 1672)) (quadraticTree 6 11750227 188936 1672))) (quadraticTree 8 27212883 295944 1672)) (quadraticTree 9 157548627 723976 1672))
theorem rank_eq_80_37 : buildWUTables 80 37 = (baseRank_80_37, tailRank_80_37) := by
  decide +kernel
private theorem baseStats_80_37 : tailBase 80 37 = (66880, 3744026, 3076252, 227092294) := by decide +kernel
private theorem plateStats_80_37 : tailPlate 80 37 = (1672, 88673) := by decide +kernel
theorem groupStats_260_80_37 : statsWU 260 80 37 = (369512, 55191466, 19126065, 9799342454) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_261_80_37 : statsWU 261 80 37 = (371184, 55627858, 19214738, 9913240766) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_267_80_37 : statsWU 267 80 37 = (381216, 58281322, 19746776, 10615111254) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_268_80_37 : statsWU 268 80 37 = (382888, 58729418, 19835449, 10735200982) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_269_80_37 : statsWU 269 80 37 = (384560, 59179186, 19924122, 10856188574) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_270_80_37 : statsWU 270 80 37 = (386232, 59630626, 20012795, 10978077374) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_271_80_37 : statsWU 271 80 37 = (387904, 60083738, 20101468, 11100870726) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_272_80_37 : statsWU 272 80 37 = (389576, 60538522, 20190141, 11224571974) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_273_80_37 : statsWU 273 80 37 = (391248, 60994978, 20278814, 11349184462) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_274_80_37 : statsWU 274 80 37 = (392920, 61453106, 20367487, 11474711534) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_275_80_37 : statsWU 275 80 37 = (394592, 61912906, 20456160, 11601156534) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_276_80_37 : statsWU 276 80 37 = (396264, 62374378, 20544833, 11728522806) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_277_80_37 : statsWU 277 80 37 = (397936, 62837522, 20633506, 11856813694) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_278_80_37 : statsWU 278 80 37 = (399608, 63302338, 20722179, 11986032542) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_280_80_37 : statsWU 280 80 37 = (402952, 64236986, 20899525, 12247267494) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_281_80_37 : statsWU 281 80 37 = (404624, 64706818, 20988198, 12379290286) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)

def baseRank_81_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1721 3481 5280) (quad 8796 12387 16053 21429)) (n (quad 26913 32505 39797 47227) (quad 54795 64050 73470 83055))) (n (n (quad 94311 105756 117390 130676) (quad 144172 157878 173214 188778)) (n (quad 204570 221967 239607 257490) (quad 276950 296665 316635 338151)))) (n (n (n (quad 359931 381975 405531 429357) (quad 453453 479024 504868 530985)) (n (quad 558537 586362 614461 643953) (quad 673718 703757 735148 766811))) (n (n (quad 798749 831997 865517 899312) (quad 934376 969711 1005322 1042160)) (n (quad 1079269 1116654 1155225 1194066) (quad 1233184 1273446 1313978 1354787))))) (n (n (n (n (quad 1396699 1438880 1481339 1524859) (quad 1568648 1612715 1657802 1703157)) (n (quad 1748791 1795403 1842283 1889442) (quad 1937538 1985901 2034544 2084082))) (n (n (quad 2133887 2183972 2234911 2286116) (quad 2337602 2389900 2442464 2495309)) (n (quad 2548925 2602806 2656969 2711861) (quad 2767018 2822457 2878584 2934975)))) (n (n (n (quad 2991649 3048969 3106553 3164420) (quad 3222892 3281627 3340646 3400228)) (n (quad 3460073 3520202 3580853 3641766) (quad 3702964 3764642 3826582 3888807))) (n (n (quad 3951471 4014396 4077607 4141215) (quad 4205084 4269239 4333750 4398521)) (n (quad 4463579 4528951 4594583 4660502) (quad 4726694 4793146 4859845 4926778)))))) (n (n (n (n (n (quad 4993933 5061298 5128861 5196611) (quad 5264537 5332628 5400874 5469265)) (n (quad 5537791 5606443 5675212 5744089) (quad 5813066 5882135 5951288 6020518))) (n (n (quad 6089818 6159181 6228601 6298072) (quad 6367588 6437144 6506735 6576356)) (n (quad 6646003 6715672 6785359 6855061) (quad 6924775 6994498 7064228 7133963)))) (n (n (n (quad 7203701 7273441 7343182 7412923) (quad 7482664 7552405 7622146 7691887)) (n (quad 7761628 7831369 7901110 7970851) (quad 8040592 8110333 8180074 8249815))) (quadraticTree 4 8319556 69741 0))) (quadraticTree 6 9435412 69741 0))) (quadraticTree 8 13898836 69741 0)) (quadraticTree 9 31752532 69741 0))
def tailRank_81_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54284 59337) (quad 64732 70483 76604 83109))) (n (n (quad 90011 97325 105064 113242) (quad 121873 130971 140549 150622)) (n (quad 161203 172306 183945 196134) (quad 208886 222216 236137 250663))))) (n (n (n (n (quad 265808 281586 298010 315095) (quad 332854 351301 370450 390315)) (n (quad 410909 432247 454342 477208) (quad 500859 525309 550571 576660))) (n (n (quad 603589 631372 660023 689556) (quad 719984 751322 783583 816781)) (n (quad 850930 886044 922136 959221) (quad 997312 1036423 1076568 1117761)))) (n (n (n (quad 1160015 1203345 1247764 1293286) (quad 1339925 1387695 1436609 1486682)) (n (quad 1537927 1590358 1643989 1698834) (quad 1754906 1812220 1870789 1930627))) (n (n (quad 1991748 2054166 2117894 2182947) (quad 2249338 2317081 2386190 2456679)) (n (quad 2528561 2601851 2676562 2752708) (quad 2830303 2909360 2989892 3071912)))))) (n (n (n (n (n (quad 3155432 3240464 3327020 3415111) (quad 3504748 3595942 3688703 3783041)) (n (quad 3878966 3976487 4075613 4176353) (quad 4278715 4382707 4488337 4595612))) (n (n (quad 4704539 4815125 4927376 5041298) (quad 5156897 5274178 5393146 5513806)) (n (quad 5636162 5760218 5885978 6013445) (quad 6142622 6273512 6406117 6540439)))) (n (n (n (quad 6676480 6814241 6953723 7094927) (quad 7237853 7382501 7528871 7676963)) (n (quad 7826777 7978313 8131571 8286551) (quad 8443253 8601677 8761823 8923691))) (quadraticTree 4 9087281 165312 1722))) (quadraticTree 6 11938913 192864 1722))) (quadraticTree 8 27753761 303072 1722)) (quadraticTree 9 161546273 743904 1722))
theorem rank_eq_81_40 : buildWUTables 81 40 = (baseRank_81_40, tailRank_81_40) := by
  decide +kernel
private theorem baseStats_81_40 : tailBase 81 40 = (69741, 3954860, 3260320, 242928280) := by decide +kernel
private theorem plateStats_81_40 : tailPlate 81 40 = (1722, 92701) := by decide +kernel
theorem groupStats_237_81_40 : statsWU 237 81 40 = (340095, 46941146, 17814377, 7633054870) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_239_81_40 : statsWU 239 81 40 = (343539, 47762540, 17999779, 7828958200) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_243_81_40 : statsWU 243 81 40 = (350427, 49425992, 18370583, 8230690468) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_244_81_40 : statsWU 244 81 40 = (352149, 49846160, 18463284, 8333211460) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_251_81_40 : statsWU 251 81 40 = (364203, 52835552, 19112191, 9074628892) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_252_81_40 : statsWU 252 81 40 = (365925, 53269496, 19204892, 9183982780) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_253_81_40 : statsWU 253 81 40 = (367647, 53705162, 19297593, 9294206278) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_254_81_40 : statsWU 254 81 40 = (369369, 54142550, 19390294, 9405302830) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_255_81_40 : statsWU 255 81 40 = (371091, 54581660, 19482995, 9517275880) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_256_81_40 : statsWU 256 81 40 = (372813, 55022492, 19575696, 9630128872) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_257_81_40 : statsWU 257 81 40 = (374535, 55465046, 19668397, 9743865250) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_258_81_40 : statsWU 258 81 40 = (376257, 55909322, 19761098, 9858488458) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_259_81_40 : statsWU 259 81 40 = (377979, 56355320, 19853799, 9974001940) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_260_81_40 : statsWU 260 81 40 = (379701, 56803040, 19946500, 10090409140) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_261_81_40 : statsWU 261 81 40 = (381423, 57252482, 20039201, 10207713502) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_262_81_40 : statsWU 262 81 40 = (383145, 57703646, 20131902, 10325918470) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_263_81_40 : statsWU 263 81 40 = (384867, 58156532, 20224603, 10445027488) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_264_81_40 : statsWU 264 81 40 = (386589, 58611140, 20317304, 10565044000) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_265_81_40 : statsWU 265 81 40 = (388311, 59067470, 20410005, 10685971450) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_266_81_40 : statsWU 266 81 40 = (390033, 59525522, 20502706, 10807813282) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_267_81_40 : statsWU 267 81 40 = (391755, 59985296, 20595407, 10930572940) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_268_81_40 : statsWU 268 81 40 = (393477, 60446792, 20688108, 11054253868) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_269_81_40 : statsWU 269 81 40 = (395199, 60910010, 20780809, 11178859510) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_270_81_40 : statsWU 270 81 40 = (396921, 61374950, 20873510, 11304393310) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_271_81_40 : statsWU 271 81 40 = (398643, 61841612, 20966211, 11430858712) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_272_81_40 : statsWU 272 81 40 = (400365, 62309996, 21058912, 11558259160) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_273_81_40 : statsWU 273 81 40 = (402087, 62780102, 21151613, 11686598098) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_274_81_40 : statsWU 274 81 40 = (403809, 63251930, 21244314, 11815878970) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_275_81_40 : statsWU 275 81 40 = (405531, 63725480, 21337015, 11946105220) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_276_81_40 : statsWU 276 81 40 = (407253, 64200752, 21429716, 12077280292) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_277_81_40 : statsWU 277 81 40 = (408975, 64677746, 21522417, 12209407630) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_278_81_40 : statsWU 278 81 40 = (410697, 65156462, 21615118, 12342490678) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_279_81_40 : statsWU 279 81 40 = (412419, 65636900, 21707819, 12476532880) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_287_81_40 : statsWU 287 81 40 = (426195, 69542396, 22449427, 13583813320) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_288_81_40 : statsWU 288 81 40 = (427917, 70038332, 22542128, 13726642888) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_289_81_40 : statsWU 289 81 40 = (429639, 70535990, 22634829, 13870466050) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_290_81_40 : statsWU 290 81 40 = (431361, 71035370, 22727530, 14015286250) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_291_81_40 : statsWU 291 81 40 = (433083, 71536472, 22820231, 14161106932) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)

def baseRank_99_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2529 5102 7727) (quad 12869 18104 23433 31271)) (n (quad 39242 47352 57955 68733) (quad 79688 93121 106765 120624))) (n (n (quad 136941 153504 170316 189564) (quad 209090 228896 251113 273637)) (n (quad 296469 321684 347232 373113) (quad 401346 429935 458879 490141)))) (n (n (n (quad 521779 553791 588084 622770) (quad 657846 695163 732887 771014)) (n (quad 811339 852082 893238 936546) (quad 980280 1024434 1070691 1117380))) (n (n (quad 1164494 1213662 1263266 1313301) (quad 1365338 1417817 1470729 1525594)) (n (quad 1580902 1636649 1694294 1752388) (quad 1810920 1871301 1932129 1993401))))) (n (n (n (n (quad 2056464 2119980 2183937 2249636) (quad 2315785 2382381 2450661 2519397)) (n (quad 2588577 2659392 2730660 2802378) (quad 2875673 2949427 3023628 3099357))) (n (n (quad 3175542 3252180 3330288 3408858) (quad 3487878 3568319 3649219 3730575)) (n (quad 3813294 3896478 3980115 4065066) (quad 4150479 4236351 4323479 4411075)))) (n (n (n (quad 4499127 4588386 4678110 4768296) (quad 4859631 4951437 5043702 5137067)) (n (quad 5230900 5325198 5420538 5516352) (quad 5612628 5709897 5807637 5905845))) (n (n (quad 6004988 6104608 6204693 6305664) (quad 6407109 6509025 6611769 6714993)) (n (quad 6818685 6923156 7028104 7133526) (quad 7239669 7346295 7453392 7561161)))))) (n (n (n (n (n (quad 7669410 7778136 7887476 7997302) (quad 8107602 8218467 8329815 8441643)) (n (quad 8553978 8666802 8780103 8893862) (quad 9008108 9122782 9237912 9353481))) (n (n (quad 9469476 9585879 9702720 9819939) (quad 9937565 10055582 10173976 10292730)) (n (quad 10411875 10531350 10651185 10771365) (quad 10891875 11012700 11133826 11255239)))) (n (n (n (quad 11376925 11498871 11621064 11743491) (quad 11866140 11988999 12112056 12235300)) (n (quad 12358720 12482305 12606045 12729930) (quad 12853950 12978096 13102359 13226730))) (n (n (quad 13351201 13475764 13600411 13725135) (quad 13849929 13974786 14099700 14224665)) (n (quad 14349675 14474725 14599810 14724925) (quad 14850066 14975229 15100410 15225606))))) (n (n (n (n (quad 15350814 15476031 15601255 15726484) (quad 15851716 15976950 16102185 16227420)) (n (quad 16352655 16477890 16603125 16728360) (quad 16853595 16978830 17104065 17229300))) (quadraticTree 4 17354535 125235 0)) (quadraticTree 5 19358295 125235 0)))) (quadraticTree 8 23365815 125235 0)) (quadraticTree 9 55425975 125235 0))
def tailRank_99_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83163))) (n (n (quad 90097 97453 105248 113496) (quad 122215 131419 141126 151350)) (n (quad 162110 173419 185297 197757) (quad 210819 224496 238809 253770))))) (n (n (n (n (quad 269401 285714 302730 320462) (quad 338931 358149 378138 398910)) (n (quad 420486 442879 466110 490191) (quad 515144 540981 567723 595383))) (n (n (quad 623982 653532 684055 715563) (quad 748077 781610 816183 851808)) (n (quad 888507 926292 965184 1005196) (quad 1046349 1088655 1132136 1176804)))) (n (n (n (quad 1222680 1269777 1318116 1367709) (quad 1418578 1470735 1524201 1578989)) (n (quad 1635120 1692606 1751469 1811721) (quad 1873383 1936468 2000997 2066982))) (n (n (quad 2134445 2203398 2273862 2345850) (quad 2419383 2494473 2571142 2649402)) (n (quad 2729274 2810771 2893914 2978715) (quad 3065196 3153369 3243255 3334867)))))) (n (n (n (n (n (quad 3428226 3523344 3620243 3718935) (quad 3819441 3921774 4025955 4131996)) (n (quad 4239919 4349736 4461468 4575128) (quad 4690736 4808305 4927855 5049399))) (n (n (quad 5172956 5298540 5426169 5555857) (quad 5687622 5821478 5957442 6095529)) (n (quad 6235755 6378135 6522685 6669420) (quad 6818355 6969505 7122884 7278506)))) (n (n (n (quad 7436385 7596534 7758966 7923694) (quad 8090730 8260086 8431774 8605805)) (n (quad 8782190 8960940 9142065 9325575) (quad 9511480 9699789 9890511 10083655))) (n (n (quad 10279229 10477241 10677699 10880610) (quad 11085981 11293819 11504130 11716920)) (n (quad 11932195 12149960 12370220 12592980) (quad 12818244 13046016 13276300 13509099))))) (n (n (n (n (quad 13744416 13982254 14222615 14465501) (quad 14710914 14958855 15209325 15462325)) (n (quad 15717855 15975915 16236505 16499625) (quad 16765275 17033455 17304165 17577405))) (quadraticTree 4 17853175 278300 2530)) (quadraticTree 5 22609575 318780 2530)))) (quadraticTree 8 34065415 399740 2530)) (quadraticTree 9 218978055 1047420 2530))
theorem rank_eq_99_45 : buildWUTables 99 45 = (baseRank_99_45, tailRank_99_45) := by
  decide +kernel
private theorem baseStats_99_45 : tailBase 99 45 = (125235, 8694345, 7130805, 653631825) := by decide +kernel
private theorem plateStats_99_45 : tailPlate 99 45 = (2530, 165945) := by decide +kernel
theorem groupStats_347_99_45 : statsWU 347 99 45 = (755205, 149177655, 48451110, 35236254955) :=
  statsWU_of_cached (by decide) baseStats_99_45 plateStats_99_45 (by decide +kernel)
theorem groupStats_348_99_45 : statsWU 348 99 45 = (757735, 150058095, 48617055, 35542648075) :=
  statsWU_of_cached (by decide) baseStats_99_45 plateStats_99_45 (by decide +kernel)

def baseRank_100_48 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2596 5239 7932) (quad 13214 18590 24061 32113)) (n (quad 40302 48629 59526 70600) (quad 81852 95660 109682 123919))) (n (n (quad 140695 157719 174992 194784) (quad 214855 235206 258053 281207)) (n (quad 304669 330601 356865 383462) (quad 412500 441892 471639 503795)))) (n (n (n (quad 536324 569227 604504 640170) (quad 676226 714618 753412 792609)) (n (quad 834101 876005 918322 962890) (quad 1007877 1053284 1100895 1148929))) (n (n (quad 1197387 1247999 1299036 1350499) (quad 1404066 1458058 1512479 1568951)) (n (quad 1625850 1683177 1742505 1802258) (quad 1862442 1924573 1987131 2050119))))) (n (n (n (n (quad 2115004 2180314 2246057 2313643) (quad 2381656 2450101 2520339 2591002)) (n (quad 2662100 2734937 2808201 2881899) (quad 2957286 3033098 3109347 3187231))) (n (n (quad 3265542 3344289 3424621 3505378) (quad 3586574 3669301 3752455 3836047)) (n (quad 3921120 4006618 4092557 4179923) (quad 4267716 4355949 4445559 4535594)))) (n (n (n (quad 4626072 4717873 4810101 4902771) (quad 4996714 5091082 5185895 5281927)) (n (quad 5378386 5475289 5573361 5671858) (quad 5770802 5870861 5971347 6072279))) (n (n (quad 6174276 6276698 6379569 6483451) (quad 6587760 6692517 6798235 6904378)) (n (quad 7010972 7118473 7226401 7334779) (quad 7444014 7553674 7663787 7774703)))))) (n (n (n (n (n (quad 7886046 7997841 8110389 8223362) (quad 8336790 8450917 8565471 8680479)) (n (quad 8796136 8912218 9028757 9145891) (quad 9263452 9381469 9500031 9619018))) (n (n (quad 9738464 9858401 9978765 10099587) (quad 10220850 10342539 10464636 10587174)) (n (quad 10710088 10833410 10957124 11081214) (quad 11205664 11330459 11455584 11581024)))) (n (n (n (quad 11706765 11832793 11959094 12085655) (quad 12212463 12339505 12466769 12594243)) (n (quad 12721915 12849774 12977809 13106009) (quad 13234364 13362864 13491499 13620260))) (n (n (quad 13749138 13878124 14007210 14136388) (quad 14265650 14394989 14524398 14653870)) (n (quad 14783399 14912979 15042604 15172269) (quad 15301969 15431699 15561455 15691233))))) (n (n (n (n (quad 15821029 15950840 16080663 16210495) (quad 16340334 16470178 16600025 16729874)) (n (quad 16859724 16989574 17119424 17249274) (quad 17379124 17508974 17638824 17768674))) (quadraticTree 4 17898524 129850 0)) (quadraticTree 5 19976124 129850 0)))) (quadraticTree 8 24131324 129850 0)) (quadraticTree 9 57372924 129850 0))
def tailRank_100_48 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105263 113523) (quad 122257 131483 141216 151475)) (n (quad 162275 173635 185570 198099) (quad 211237 225003 239412 254483))))) (n (n (n (n (quad 270231 286675 303830 321715) (quad 340345 359739 379912 400883)) (n (quad 422667 445283 468746 493075) (quad 518285 544395 571420 599379))) (n (n (quad 628287 658163 689022 720883) (quad 753761 787675 822640 858675)) (n (quad 895795 934019 973362 1013843) (quad 1055477 1098283 1142276 1187475)))) (n (n (n (quad 1233895 1281555 1330470 1380659) (quad 1432137 1484923 1539032 1594483)) (n (quad 1651291 1709475 1769050 1830035) (quad 1892445 1956299 2021612 2088403))) (n (n (quad 2156687 2226483 2297806 2370675) (quad 2445105 2521115 2598720 2677939)) (n (quad 2758787 2841283 2925442 3011283) (quad 3098821 3188075 3279060 3371795)))))) (n (n (n (n (n (quad 3466295 3562579 3660662 3760563) (quad 3862297 3965883 4071336 4178675)) (n (quad 4287915 4399075 4512170 4627219) (quad 4744237 4863243 4984252 5107283))) (n (n (quad 5232351 5359475 5488670 5619955) (quad 5753345 5888858 6026510 6166318)) (n (quad 6308298 6452467 6598841 6747436) (quad 6898268 7051352 7206703 7364336)))) (n (n (n (quad 7524265 7686504 7851067 8017967) (quad 8187217 8358830 8532818 8709193)) (n (quad 8887967 9069151 9252756 9438793) (quad 9627272 9818203 10011596 10207460))) (n (n (quad 10405804 10606637 10809967 11015802) (quad 11224150 11435018 11648413 11864342)) (n (quad 12082811 12303826 12527393 12753517) (quad 12982203 13213456 13447280 13683679))))) (n (n (n (n (quad 13922657 14164217 14408362 14655095) (quad 14904418 15156333 15410842 15667946)) (n (quad 15927646 16189943 16454837 16722328) (quad 16992416 17265101 17540383 17818262))) (quadraticTree 4 18098738 283073 2597)) (quadraticTree 5 22939546 324625 2597)))) (quadraticTree 8 34615658 407729 2597)) (quadraticTree 9 223760362 1072561 2597))
theorem rank_eq_100_48 : buildWUTables 100 48 = (baseRank_100_48, tailRank_100_48) := by
  decide +kernel
private theorem baseStats_100_48 : tailBase 100 48 = (129850, 9110276, 7501802, 691949874) := by decide +kernel
private theorem plateStats_100_48 : tailPlate 100 48 = (2597, 172578) := by decide +kernel
theorem groupStats_289_100_48 : statsWU 289 100 48 = (623280, 105082411, 40291622, 20842890929) :=
  statsWU_of_cached (by decide) baseStats_100_48 plateStats_100_48 (by decide +kernel)
theorem groupStats_338_100_48 : statsWU 338 100 48 = (750533, 145039853, 48747944, 33414978317) :=
  statsWU_of_cached (by decide) baseStats_100_48 plateStats_100_48 (by decide +kernel)

def baseRank_118_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3563 7178 10856) (quad 18082 25420 32871 43862)) (n (quad 55013 66333 81174 96228) (quad 111497 130272 149304 168600))) (n (n (quad 191379 214461 237849 264698) (quad 291890 319430 350404 381760)) (n (quad 413502 448649 484214 520200) (quad 559559 599369 639632 683233)))) (n (n (n (quad 727315 771879 819743 868115) (quad 916995 969134 1021805 1075007)) (n (quad 1131424 1188394 1245915 1306604) (quad 1367864 1429692 1494638 1560170))) (n (n (quad 1626284 1695463 1765240 1835610) (quad 1908989 1982975 2057562 2135100)) (n (quad 2213252 2292013 2373665 2455939) (quad 2538827 2624548 2710895 2797864))))) (n (n (n (n (quad 2887603 2977976 3068973 3162682) (quad 3257026 3352002 3449624 3547889)) (n (quad 3646785 3748269 3850394 3953158) (quad 4058441 4164373 4270940 4379968))) (n (n (quad 4489641 4599957 4712664 4826024) (quad 4940023 5056355 5173336 5290964)) (n (quad 5410855 5531403 5652594 5775990) (quad 5900039 6024739 6151574 6279070)))) (n (n (n (quad 6407213 6537433 6668310 6799842) (quad 6933381 7067585 7202440 7339244)) (n (quad 7476709 7614833 7754836 7895508) (quad 8036835 8179983 8323796 8468272))) (n (n (quad 8614499 8761399 8908958 9058210) (quad 9208131 9358719 9510930 9663818)) (n (quad 9817369 9972485 10128274 10284734) (quad 10442689 10601325 10760628 10921368)))))) (n (n (n (n (n (quad 11082785 11244877 11408336 11572480) (quad 11737295 11903419 12070224 12237708)) (n (quad 12406431 12575843 12745930 12917198) (quad 13089151 13261787 13435534 13609974))) (n (n (quad 13785093 13961265 14138126 14315674) (quad 14494205 14673433 14853344 15034180)) (n (quad 15215709 15397929 15581004 15764780) (quad 15949243 16134503 16320460 16507112)))) (n (n (n (quad 16694491 16882575 17071350 17260794) (quad 17450940 17641719 17833164 18025254)) (n (quad 18217974 18411303 18605275 18799820) (quad 18994972 19190711 19387021 19583882))) (n (n (quad 19781329 19979291 20177803 20376846) (quad 20576403 20776455 20977038 21178080)) (n (quad 21379617 21581631 21784104 21987019) (quad 22190359 22394107 22598247 22802763))))) (n (n (n (n (quad 23007639 23212860 23418411 23624277) (quad 23830444 24036898 24243625 24450612)) (n (quad 24657846 24865314 25073004 25280904) (quad 25489002 25697287 25905748 26114374))) (n (n (quad 26323155 26532081 26741142 26950329) (quad 27159633 27369045 27578557 27788161)) (n (quad 27997849 28207614 28417449 28627347) (quad 28837302 29047308 29257359 29467450)))) (n (n (n (quad 29677576 29887732 30097914 30308118) (quad 30518340 30728577 30938826 31149084)) (n (quad 31359349 31569619 31779892 31990167) (quad 32200443 32410719 32620995 32831271))) (quadraticTree 4 33041547 210276 0))))) (quadraticTree 8 36405963 210276 0)) (quadraticTree 9 90236619 210276 0))
def tailRank_118_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151524)) (n (quad 162352 173747 185729 198315) (quad 211525 225376 239889 255080))))) (n (n (n (n (quad 270971 287578 304923 323022) (quad 341898 361566 382050 403365)) (n (quad 425535 448575 472510 497354) (quad 523133 549861 577564 606256))) (n (n (quad 635963 666699 698490 731350) (quad 765305 800369 836568 873916)) (n (quad 912439 952151 993078 1035234) (quad 1078645 1123325 1169300 1216584)))) (n (n (n (quad 1265203 1315171 1366514 1419246) (quad 1473393 1528969 1586000 1644500)) (n (quad 1704495 1765999 1829038 1893626) (quad 1959789 2027541 2096908 2167904))) (n (n (quad 2240555 2314875 2390890 2468614) (quad 2548073 2629281 2712264 2797036)) (n (quad 2883623 2972039 3062310 3154450) (quad 3248485 3344429 3442308 3542136)))))) (n (n (n (n (n (quad 3643939 3747731 3853538 3961374) (quad 4071265 4183225 4297280 4413444)) (n (quad 4531743 4652191 4774814 4899626) (quad 5026653 5155909 5287420 5421200))) (n (n (quad 5557275 5695659 5836378 5979446) (quad 6124889 6272721 6422968 6575644)) (n (quad 6730775 6888375 7048470 7211074) (quad 7376213 7543901 7714164 7887016)))) (n (n (n (quad 8062483 8240579 8421330 8604750) (quad 8790864 8979687 9171243 9365547)) (n (quad 9562623 9762486 9965159 10170658) (quad 10379005 10590216 10804313 11021312))) (n (n (quad 11241234 11464096 11689918 11918717) (quad 12150513 12385323 12623166 12864060)) (n (quad 13108023 13355073 13605228 13858505) (quad 14114921 14374493 14637237 14903169))))) (n (n (n (n (quad 15172305 15444660 15720249 15999087) (quad 16281188 16566566 16855235 17147208)) (n (quad 17442498 17741118 18043080 18348396) (quad 18657078 18969137 19284584 19603430))) (n (n (quad 19925685 20251359 20580462 20913003) (quad 21248991 21588435 21931343 22277723)) (n (quad 22627583 22980930 23337771 23698113) (quad 24061962 24429324 24800205 25174610)))) (n (n (n (quad 25552544 25934012 26319018 26707566) (quad 27099660 27495303 27894498 28297248)) (n (quad 28703555 29113421 29526848 29943837) (quad 30364389 30788505 31216185 31647429))) (quadraticTree 4 32082237 438372 3564))))) (quadraticTree 8 39523869 495396 3564)) (quadraticTree 9 282674205 1407780 3564))
theorem rank_eq_118_53 : buildWUTables 118 53 = (baseRank_118_53, tailRank_118_53) := by
  decide +kernel
private theorem baseStats_118_53 : tailBase 118 53 = (210276, 17424693, 14271543, 1563044769) := by decide +kernel
private theorem plateStats_118_53 : tailPlate 118 53 = (3564, 278487) := by decide +kernel
theorem groupStats_321_118_53 : statsWU 321 118 53 = (937332, 177013485, 71082891, 39114154233) :=
  statsWU_of_cached (by decide) baseStats_118_53 plateStats_118_53 (by decide +kernel)
theorem groupStats_342_118_53 : statsWU 342 118 53 = (1012176, 201861693, 76931118, 47366503569) :=
  statsWU_of_cached (by decide) baseStats_118_53 plateStats_118_53 (by decide +kernel)
theorem groupStats_343_118_53 : statsWU 343 118 53 = (1015740, 203084145, 77209605, 47785804605) :=
  statsWU_of_cached (by decide) baseStats_118_53 plateStats_118_53 (by decide +kernel)
theorem groupStats_344_118_53 : statsWU 344 118 53 = (1019304, 204310161, 77488092, 48207554109) :=
  statsWU_of_cached (by decide) baseStats_118_53 plateStats_118_53 (by decide +kernel)
theorem groupStats_345_118_53 : statsWU 345 118 53 = (1022868, 205539741, 77766579, 48631759209) :=
  statsWU_of_cached (by decide) baseStats_118_53 plateStats_118_53 (by decide +kernel)

end Koala7000.Anchor25QCert
