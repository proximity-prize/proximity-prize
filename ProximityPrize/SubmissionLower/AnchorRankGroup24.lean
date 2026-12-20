import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_43_20 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 503 1025 1568) (quad 2608 3685 4800 6404)) (n (quad 8060 9768 11954 14204) (quad 16517 19294 22144 25065))) (n (n (quad 28433 31880 35403 39353) (quad 43385 47495 52010 56608)) (n (quad 61286 66345 71489 76712) (quad 82294 87960 93707 99788)))) (n (n (n (quad 105955 112202 118761 125405) (quad 132131 139144 146244 153425)) (n (quad 160871 168403 176018 183873) (quad 191816 199841 208084 216414))) (n (n (quad 224828 233435 242131 250910) (quad 259860 268898 278021 287290)) (n (quad 296649 306092 315659 325315) (quad 335057 344898 354830 364847))))) (n (n (n (n (quad 374941 385126 395374 405699) (quad 416094 426552 437067 447633)) (n (quad 458244 468895 479581 490297) (quad 501039 511803 522585 533382))) (n (n (quad 544191 555009 565834 576664) (quad 587497 598332 609168 620004)) (n (quad 630840 641676 652512 663348) (quad 674184 685020 695856 706692)))) (quadraticTree 5 717528 10836 0))) (quadraticTree 7 1064280 10836 0)) (quadraticTree 8 2451288 10836 0)) (quadraticTree 9 5225304 10836 0))
def tailRank_43_20 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4949 5811)) (n (quad 6778 7859 9060 10390) (quad 11855 13464 15223 17141)))) (n (n (n (quad 19224 21481 23918 26544) (quad 29365 32390 35625 39079)) (n (quad 42758 46671 50824 55226) (quad 59883 64804 69995 75465))) (n (n (quad 81220 87269 93618 100276) (quad 107249 114546 122173 130139)) (n (quad 138450 147115 156140 165534) (quad 175303 185456 195999 206941))))) (n (n (n (n (quad 218288 230048 242228 254835) (quad 267876 281358 295287 309669)) (n (quad 324510 339815 355589 371837) (quad 388563 405771 423465 441648))) (n (n (quad 460323 479493 499160 519326) (quad 539993 561162 582834 605010)) (n (quad 627690 650874 674562 698754) (quad 723450 748650 774354 800562)))) (quadraticTree 5 827274 27216 504))) (quadraticTree 7 1948170 43344 504)) (quadraticTree 8 11592714 107856 504)) (quadraticTree 9 55654410 236880 504))
theorem rank_eq_43_20 : buildWUTables 43 20 = (baseRank_43_20, tailRank_43_20) := by
  decide +kernel
private theorem baseStats_43_20 : tailBase 43 20 = (10836, 322728, 265594, 10444644) := by decide +kernel
private theorem plateStats_43_20 : tailPlate 43 20 = (504, 14336) := by decide +kernel
theorem groupStats_178_43_20 : statsWU 178 43 20 = (79380, 7896840, 2215290, 953027460) :=
  statsWU_of_cached (by decide) baseStats_43_20 plateStats_43_20 (by decide +kernel)
theorem groupStats_179_43_20 : statsWU 179 43 20 = (79884, 7987056, 2229626, 969176124) :=
  statsWU_of_cached (by decide) baseStats_43_20 plateStats_43_20 (by decide +kernel)
theorem groupStats_180_43_20 : statsWU 180 43 20 = (80388, 8077776, 2243962, 985505724) :=
  statsWU_of_cached (by decide) baseStats_43_20 plateStats_43_20 (by decide +kernel)
theorem groupStats_181_43_20 : statsWU 181 43 20 = (80892, 8169000, 2258298, 1002017268) :=
  statsWU_of_cached (by decide) baseStats_43_20 plateStats_43_20 (by decide +kernel)

def baseRank_62_28 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1014 2055 3128) (quad 5206 7340 9531 12719)) (n (quad 15986 19335 23668 28102) (quad 32639 38145 43771 49518))) (n (n (quad 56216 63050 70020 77920) (quad 85969 94166 103269 112531)) (n (quad 121950 132248 142712 153339) (quad 164815 176461 188274 200904)))) (n (n (n (quad 213708 226681 240440 254374) (quad 268481 283339 298376 313585)) (n (quad 329514 345620 361902 378867) (quad 396013 413333 431305 449456))) (n (n (quad 467785 486729 505856 525159) (quad 545046 565114 585362 606157)) (n (quad 627137 648295 669969 691826) (quad 713865 736383 759088 781973))))) (n (n (n (n (quad 805306 828824 852526 876639) (quad 900941 925425 950289 975340)) (n (quad 1000577 1026157 1051928 1077883) (quad 1104150 1130606 1157250 1184169))) (n (n (quad 1211281 1238579 1266121 1293854) (quad 1321777 1349907 1378232 1406745)) (n (quad 1435434 1464317 1493357 1522572) (quad 1551951 1581486 1611166 1641010)))) (n (n (n (quad 1670980 1701095 1731345 1761721) (quad 1792214 1822815 1853516 1884309)) (n (quad 1915186 1946140 1977164 2008251) (quad 2039395 2070590 2101830 2133110))) (n (n (quad 2164425 2195770 2227141 2258534) (quad 2289945 2321371 2352809 2384256)) (n (quad 2415710 2447169 2478631 2510095) (quad 2541560 2573025 2604490 2635955)))))) (quadraticTree 7 2667420 31465 0)) (quadraticTree 8 6694940 31465 0)) (quadraticTree 9 14749980 31465 0))
def tailRank_62_28 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15399 17388)))) (n (n (n (quad 19561 21929 24501 27289) (quad 30301 33550 37044 40796)) (n (quad 44814 49112 53697 58583) (quad 63778 69295 75142 81333))) (n (n (quad 87875 94782 102062 109728) (quad 117788 126256 135139 144451)) (n (quad 154200 164399 175056 186185) (quad 197793 209894 222496 235612))))) (n (n (n (n (quad 249250 263424 278141 293415) (quad 309254 325671 342674 360277)) (n (quad 378487 397318 416778 436880) (quad 457632 479048 501135 523907))) (n (n (quad 547372 571543 596428 622041) (quad 648389 675486 703340 731964)) (n (quad 761366 791559 822551 854354) (quad 886977 920431 954725 989870)))) (n (n (n (quad 1025875 1062750 1100505 1139149) (quad 1178691 1219140 1260504 1302791)) (n (quad 1346009 1390165 1435266 1481319) (quad 1528330 1576305 1625250 1675170))) (n (n (quad 1726070 1777955 1830829 1884696) (quad 1939560 1995424 2052291 2110164)) (n (quad 2169045 2228936 2289839 2351755) (quad 2414685 2478630 2543590 2609565)))))) (quadraticTree 7 2676555 68005 1015)) (quadraticTree 8 19631115 197925 1015)) (quadraticTree 9 103429515 457765 1015))
theorem rank_eq_62_28 : buildWUTables 62 28 = (baseRank_62_28, tailRank_62_28) := by
  decide +kernel
private theorem baseStats_62_28 : tailBase 62 28 = (31465, 1360100, 1115485, 63772450) := by decide +kernel
private theorem plateStats_62_28 : tailPlate 62 28 = (1015, 41615) := by decide +kernel
theorem groupStats_141_62_28 : statsWU 141 62 28 = (112665, 9601900, 4444685, 943615050) :=
  statsWU_of_cached (by decide) baseStats_62_28 plateStats_62_28 (by decide +kernel)
theorem groupStats_142_62_28 : statsWU 142 62 28 = (113680, 9746030, 4486300, 964081510) :=
  statsWU_of_cached (by decide) baseStats_62_28 plateStats_62_28 (by decide +kernel)
theorem groupStats_143_62_28 : statsWU 143 62 28 = (114695, 9891175, 4527915, 984837245) :=
  statsWU_of_cached (by decide) baseStats_62_28 plateStats_62_28 (by decide +kernel)
theorem groupStats_144_62_28 : statsWU 144 62 28 = (115710, 10037335, 4569530, 1005884285) :=
  statsWU_of_cached (by decide) baseStats_62_28 plateStats_62_28 (by decide +kernel)
theorem groupStats_145_62_28 : statsWU 145 62 28 = (116725, 10184510, 4611145, 1027224660) :=
  statsWU_of_cached (by decide) baseStats_62_28 plateStats_62_28 (by decide +kernel)
theorem groupStats_146_62_28 : statsWU 146 62 28 = (117740, 10332700, 4652760, 1048860400) :=
  statsWU_of_cached (by decide) baseStats_62_28 plateStats_62_28 (by decide +kernel)
theorem groupStats_172_62_28 : statsWU 172 62 28 = (144130, 14541905, 5734750, 1721713035) :=
  statsWU_of_cached (by decide) baseStats_62_28 plateStats_62_28 (by decide +kernel)
theorem groupStats_179_62_28 : statsWU 179 62 28 = (151235, 15792385, 6026055, 1941825935) :=
  statsWU_of_cached (by decide) baseStats_62_28 plateStats_62_28 (by decide +kernel)
theorem groupStats_204_62_28 : statsWU 204 62 28 = (176610, 20664385, 7066430, 2878569435) :=
  statsWU_of_cached (by decide) baseStats_62_28 plateStats_62_28 (by decide +kernel)
theorem groupStats_209_62_28 : statsWU 209 62 28 = (181685, 21714910, 7274505, 3096038260) :=
  statsWU_of_cached (by decide) baseStats_62_28 plateStats_62_28 (by decide +kernel)
theorem groupStats_225_62_28 : statsWU 225 62 28 = (197925, 25247110, 7940345, 3864636860) :=
  statsWU_of_cached (by decide) baseStats_62_28 plateStats_62_28 (by decide +kernel)
theorem groupStats_226_62_28 : statsWU 226 62 28 = (198940, 25476500, 7981960, 3916479000) :=
  statsWU_of_cached (by decide) baseStats_62_28 plateStats_62_28 (by decide +kernel)
theorem groupStats_227_62_28 : statsWU 227 62 28 = (199955, 25706905, 8023575, 3968780935) :=
  statsWU_of_cached (by decide) baseStats_62_28 plateStats_62_28 (by decide +kernel)
theorem groupStats_228_62_28 : statsWU 228 62 28 = (200970, 25938325, 8065190, 4021544695) :=
  statsWU_of_cached (by decide) baseStats_62_28 plateStats_62_28 (by decide +kernel)
theorem groupStats_230_62_28 : statsWU 230 62 28 = (203000, 26404210, 8148420, 4128465810) :=
  statsWU_of_cached (by decide) baseStats_62_28 plateStats_62_28 (by decide +kernel)
theorem groupStats_246_62_28 : statsWU 246 62 28 = (219240, 30277450, 8814260, 5052578650) :=
  statsWU_of_cached (by decide) baseStats_62_28 plateStats_62_28 (by decide +kernel)

def baseRank_63_31 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1055 2140 3255) (quad 5421 7644 9924 13248)) (n (quad 16653 20139 24659 29281) (quad 34005 39750 45615 51600))) (n (n (quad 58590 65715 72975 81221) (quad 89614 98154 107658 117318)) (n (quad 127134 137889 148806 159885) (quad 171875 184030 196350 209550)))) (n (n (n (quad 222915 236446 250824 265367) (quad 280076 295600 311288 327143)) (n (quad 343780 360581 377549 395267) (quad 413148 431197 449963 468892))) (n (n (quad 487989 507771 527715 547828) (quad 568593 589520 610616 632332)) (n (quad 654209 676256 698890 721685) (quad 744650 768170 791850 815701))))) (n (n (n (n (quad 840074 864607 889311 914505) (quad 939858 965383 991365 1017506)) (n (quad 1043819 1070557 1097453 1124522) (quad 1151983 1179602 1207394 1235546))) (n (n (quad 1263855 1292338 1321148 1350115) (quad 1379256 1408692 1438284 1468051)) (n (quad 1498080 1528265 1558625 1589215) (quad 1619960 1650881 1681999 1713272)))) (n (n (n (quad 1744721 1776335 1808104 1840018) (quad 1872067 1904242 1936534 1968934)) (n (quad 2001434 2034026 2066702 2099455) (quad 2132278 2165164 2198107 2231101))) (n (n (quad 2264140 2297219 2330333 2363477) (quad 2396647 2429839 2463049 2496274)) (n (quad 2529511 2562757 2596010 2629268) (quad 2662529 2695792 2729056 2762320)))))) (quadraticTree 7 2795584 33264 0)) (quadraticTree 8 7053376 33264 0)) (quadraticTree 9 15568960 33264 0))
def tailRank_63_31 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21944 24528 27331) (quad 30364 33638 37164 40952)) (n (quad 45014 49360 54001 58948) (quad 64212 69803 75733 82012))) (n (n (quad 88651 95661 103053 110837) (quad 119025 127627 136654 146117)) (n (quad 156027 166394 177230 188545) (quad 200350 212656 225474 238814))))) (n (n (n (n (quad 252688 267106 282079 297618) (quad 313734 330437 347739 365650)) (n (quad 384181 403343 423147 443603) (quad 464723 486517 508996 532171))) (n (n (quad 556053 580652 605980 632047) (quad 658864 686442 714792 743924)) (n (quad 773850 804580 836125 868496) (quad 901704 935759 970673 1006456)))) (n (n (n (quad 1043119 1080673 1119128 1158494) (quad 1198781 1239998 1282154 1325258)) (n (quad 1369318 1414342 1460338 1507313) (quad 1555274 1604228 1654181 1705139))) (n (n (quad 1757108 1810093 1864099 1919131) (quad 1975193 2032289 2090423 2149598)) (n (quad 2209817 2271083 2333398 2396764) (quad 2461183 2526656 2593184 2660768)))))) (quadraticTree 7 2729408 69696 1056)) (quadraticTree 8 20233664 204864 1056)) (quadraticTree 9 107146688 475200 1056))
theorem rank_eq_63_31 : buildWUTables 63 31 = (baseRank_63_31, tailRank_63_31) := by
  decide +kernel
private theorem baseStats_63_31 : tailBase 63 31 = (33264, 1462208, 1205776, 69689488) := by decide +kernel
private theorem plateStats_63_31 : tailPlate 63 31 = (1056, 44176) := by decide +kernel
theorem groupStats_141_63_31 : statsWU 141 63 31 = (116688, 9971456, 4695680, 981013264) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_142_63_31 : statsWU 142 63 31 = (117744, 10121408, 4739856, 1002306448) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_143_63_31 : statsWU 143 63 31 = (118800, 10272416, 4784032, 1023900592) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_144_63_31 : statsWU 144 63 31 = (119856, 10424480, 4828208, 1045797808) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_145_63_31 : statsWU 145 63 31 = (120912, 10577600, 4872384, 1068000208) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_146_63_31 : statsWU 146 63 31 = (121968, 10731776, 4916560, 1090509904) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_147_63_31 : statsWU 147 63 31 = (123024, 10887008, 4960736, 1113329008) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_165_63_31 : statsWU 165 63 31 = (142032, 13861760, 5755904, 1579389328) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_167_63_31 : statsWU 167 63 31 = (144144, 14213408, 5844256, 1637939248) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_168_63_31 : statsWU 168 63 31 = (145200, 14390816, 5888432, 1667743792) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_169_63_31 : statsWU 169 63 31 = (146256, 14569280, 5932608, 1697904208) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_170_63_31 : statsWU 170 63 31 = (147312, 14748800, 5976784, 1728422608) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_171_63_31 : statsWU 171 63 31 = (148368, 14929376, 6020960, 1759301104) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_172_63_31 : statsWU 172 63 31 = (149424, 15111008, 6065136, 1790541808) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_173_63_31 : statsWU 173 63 31 = (150480, 15293696, 6109312, 1822146832) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_229_63_31 : statsWU 229 63 31 = (209616, 27209600, 8583168, 4238650768) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_230_63_31 : statsWU 230 63 31 = (210672, 27452480, 8627344, 4294513168) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_231_63_31 : statsWU 231 63 31 = (211728, 27696416, 8671520, 4350862384) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_232_63_31 : statsWU 232 63 31 = (212784, 27941408, 8715696, 4407700528) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_235_63_31 : statsWU 235 63 31 = (215952, 28682720, 8848224, 4581169648) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_238_63_31 : statsWU 238 63 31 = (219120, 29433536, 8980752, 4759115152) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_243_63_31 : statsWU 243 63 31 = (224400, 30706016, 9201632, 5065793392) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_244_63_31 : statsWU 244 63 31 = (225456, 30963680, 9245808, 5128663408) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_245_63_31 : statsWU 245 63 31 = (226512, 31222400, 9289984, 5192049808) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)
theorem groupStats_246_63_31 : statsWU 246 63 31 = (227568, 31482176, 9334160, 5255954704) :=
  statsWU_of_cached (by decide) baseStats_63_31 plateStats_63_31 (by decide +kernel)

def baseRank_64_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1088 2207 3356) (quad 5589 7881 10230 13656)) (n (quad 17166 20757 25415 30179) (quad 35045 40965 47010 53175))) (n (n (quad 60378 67722 75201 83699) (quad 92351 101150 110946 120906)) (n (quad 131022 142110 153369 164790) (quad 177155 189695 202400 216018)))) (n (n (n (quad 229812 243771 258610 273625) (quad 288805 304832 321035 337403)) (n (quad 354585 371943 389466 407770) (quad 426250 444895 464288 483857))) (n (n (quad 503591 524040 544665 565455) (quad 586927 608575 630388 652850)) (n (quad 675488 698291 721710 745305) (quad 769065 793408 817927 842611))))) (n (n (n (n (quad 867845 893255 918830 944922) (quad 971190 997623 1024540 1051633)) (n (quad 1078891 1106600 1134485 1162535) (quad 1191003 1219647 1248456 1277650))) (n (n (quad 1307020 1336555 1366442 1396505) (quad 1426733 1457280 1488003 1518891)) (n (quad 1550065 1581415 1612930 1644698) (quad 1676642 1708751 1741080 1773585)))) (n (n (n (quad 1806255 1839112 1872145 1905343) (quad 1938696 1972194 2005827 2039586)) (n (quad 2073462 2107446 2141530 2175706) (quad 2209966 2244303 2278710 2313180))) (n (n (quad 2347707 2382285 2416908 2451571) (quad 2486269 2520997 2555751 2590527)) (n (quad 2625321 2660130 2694951 2729781) (quad 2764618 2799460 2834305 2869152)))))) (quadraticTree 7 2904000 34848 0)) (quadraticTree 8 7364544 34848 0)) (quadraticTree 9 16285632 34848 0))
def tailRank_64_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24530 27335) (quad 30371 33649 37180 40975)) (n (quad 45045 49401 54054 59015) (quad 64295 69905 75856 82159))) (n (n (quad 88825 95865 103290 111111) (quad 119339 127985 137060 146575)) (n (quad 156541 166969 177870 189255) (quad 201135 213521 226424 239855))))) (n (n (n (n (quad 253825 268345 283426 299079) (quad 315315 332145 349580 367631)) (n (quad 386309 405625 425590 446215) (quad 467511 489489 512160 535535))) (n (n (quad 559625 584441 609994 636295) (quad 663355 691185 719796 749199)) (n (quad 779405 810425 842270 874951) (quad 908479 942865 978120 1014255)))) (n (n (n (quad 1051281 1089209 1128050 1167815) (quad 1208514 1250157 1292754 1336314)) (n (quad 1380846 1426359 1472861 1520360) (quad 1568864 1618380 1668915 1720476))) (n (n (quad 1773069 1826700 1881375 1937099) (quad 1993877 2051714 2110614 2170581)) (n (quad 2231619 2293731 2356920 2421189) (quad 2486540 2552975 2620496 2689104)))))) (quadraticTree 7 2758800 70785 1089)) (quadraticTree 8 20670672 210177 1089)) (quadraticTree 9 110020944 488961 1089))
theorem rank_eq_64_34 : buildWUTables 64 34 = (baseRank_64_34, tailRank_64_34) := by
  decide +kernel
private theorem baseStats_64_34 : tailBase 64 34 = (34848, 1556544, 1283744, 75376224) := by decide +kernel
private theorem plateStats_64_34 : tailPlate 64 34 = (1089, 46288) := by decide +kernel
theorem groupStats_236_64_34 : statsWU 236 64 34 = (223245, 29816094, 9291568, 4784170842) :=
  statsWU_of_cached (by decide) baseStats_64_34 plateStats_64_34 (by decide +kernel)
theorem groupStats_237_64_34 : statsWU 237 64 34 = (224334, 30074187, 9337856, 4845338883) :=
  statsWU_of_cached (by decide) baseStats_64_34 plateStats_64_34 (by decide +kernel)
theorem groupStats_241_64_34 : statsWU 241 64 34 = (228690, 31117449, 9523008, 5095205577) :=
  statsWU_of_cached (by decide) baseStats_64_34 plateStats_64_34 (by decide +kernel)
theorem groupStats_242_64_34 : statsWU 242 64 34 = (229779, 31380987, 9569296, 5158981773) :=
  statsWU_of_cached (by decide) baseStats_64_34 plateStats_64_34 (by decide +kernel)
theorem groupStats_254_64_34 : statsWU 254 64 34 = (242847, 34628385, 10124752, 5966115903) :=
  statsWU_of_cached (by decide) baseStats_64_34 plateStats_64_34 (by decide +kernel)
theorem groupStats_255_64_34 : statsWU 255 64 34 = (243936, 34906080, 10171040, 6036928128) :=
  statsWU_of_cached (by decide) baseStats_64_34 plateStats_64_34 (by decide +kernel)
theorem groupStats_256_64_34 : statsWU 256 64 34 = (245025, 35184864, 10217328, 6108296832) :=
  statsWU_of_cached (by decide) baseStats_64_34 plateStats_64_34 (by decide +kernel)
theorem groupStats_257_64_34 : statsWU 257 64 34 = (246114, 35464737, 10263616, 6180224193) :=
  statsWU_of_cached (by decide) baseStats_64_34 plateStats_64_34 (by decide +kernel)

def baseRank_65_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1121 2273 3456) (quad 5756 8115 10533 14061)) (n (quad 17673 21369 26165 31067) (quad 36075 42170 48390 54735))) (n (n (quad 62151 69708 77406 86156) (quad 95060 104118 114206 124458)) (n (quad 134874 146295 157887 169650) (quad 182390 195305 208395 222431)))) (n (n (n (quad 236643 251031 266332 281808) (quad 297461 313993 330700 347584)) (n (quad 365314 383218 401300 420194) (quad 439262 458508 478533 498731))) (n (n (quad 519108 540230 561525 582999) (quad 605185 627543 650081 673297)) (n (quad 696685 720253 744466 768850) (quad 793415 818591 843938 869466))))) (n (n (n (n (quad 895572 921848 948306 975308) (quad 1002480 1029834 1057699 1085733)) (n (quad 1113950 1142644 1171507 1200553) (quad 1230043 1259701 1289543 1319795))) (n (n (quad 1350215 1380819 1411800 1442948) (quad 1474281 1505957 1537800 1569828)) (n (quad 1602166 1634670 1667360 1700326) (quad 1733458 1766776 1800337 1834063)))) (n (n (n (quad 1867976 1902098 1936385 1970859) (quad 2005509 2040324 2075294 2110409)) (n (quad 2145659 2181035 2216528 2252129) (quad 2287830 2323623 2359500 2395454))) (n (n (quad 2431478 2467565 2503709 2539904) (quad 2576144 2612424 2648739 2685084)) (n (quad 2721455 2757848 2794259 2830685) (quad 2867123 2903570 2940024 2976483)))))) (n (n (n (n (n (quad 3012945 3049409 3085874 3122339) (quad 3158804 3195269 3231734 3268199)) (n (quad 3304664 3341129 3377594 3414059) (quad 3450524 3486989 3523454 3559919))) (quadraticTree 4 3596384 36465 0)) (quadraticTree 5 4179824 36465 0)) (quadraticTree 6 5346704 36465 0))) (quadraticTree 8 7680464 36465 0)) (quadraticTree 9 17015504 36465 0))
def tailRank_65_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24530 27336) (quad 30373 33653 37187 40986)) (n (quad 45061 49424 54085 59056) (quad 64348 69972 75939 82261))) (n (n (quad 88948 96012 103464 111315) (quad 119576 128259 137374 146933)) (n (quad 156947 167427 178384 189830) (quad 201775 214231 227209 240720))))) (n (n (n (n (quad 254775 269386 284563 300318) (quad 316662 333606 351161 369339)) (n (quad 388150 407606 427718 448497) (quad 469954 492101 514948 538507))) (n (n (quad 562789 587805 613566 640084) (quad 667369 695433 724287 753942)) (n (quad 784409 815700 847825 880796) (quad 914624 949320 984895 1021361)))) (n (n (n (quad 1058728 1097008 1136212 1176351) (quad 1217436 1259478 1302487 1346473)) (n (quad 1391446 1437415 1484389 1532377) (quad 1581387 1631427 1682505 1734628))) (n (n (quad 1787803 1842037 1897336 1953706) (quad 2011153 2069682 2129298 2190006)) (n (quad 2251810 2314714 2378722 2443837) (quad 2510062 2577400 2645853 2715423)))))) (n (n (n (n (n (quad 2786112 2857921 2930851 3004903) (quad 3080077 3156373 3233791 3312331)) (n (quad 3391993 3472777 3554683 3637711) (quad 3721861 3807133 3893527 3981043))) (quadraticTree 4 4069681 89760 1122)) (quadraticTree 5 5640481 107712 1122)) (quadraticTree 6 9643777 143616 1122))) (quadraticTree 8 21097153 215424 1122)) (quadraticTree 9 112867777 502656 1122))
theorem rank_eq_65_37 : buildWUTables 65 37 = (baseRank_65_37, tailRank_65_37) := by
  decide +kernel
private theorem baseStats_65_37 : tailBase 65 37 = (36465, 1654576, 1364352, 81388384) := by decide +kernel
private theorem plateStats_65_37 : tailPlate 65 37 = (1122, 48433) := by decide +kernel
theorem groupStats_248_65_37 : statsWU 248 65 37 = (242913, 33963688, 10276024, 5720205832) :=
  statsWU_of_cached (by decide) baseStats_65_37 plateStats_65_37 (by decide +kernel)
theorem groupStats_249_65_37 : statsWU 249 65 37 = (244035, 34243066, 10324457, 5789770954) :=
  statsWU_of_cached (by decide) baseStats_65_37 plateStats_65_37 (by decide +kernel)
theorem groupStats_250_65_37 : statsWU 250 65 37 = (245157, 34523566, 10372890, 5859895954) :=
  statsWU_of_cached (by decide) baseStats_65_37 plateStats_65_37 (by decide +kernel)
theorem groupStats_251_65_37 : statsWU 251 65 37 = (246279, 34805188, 10421323, 5930583076) :=
  statsWU_of_cached (by decide) baseStats_65_37 plateStats_65_37 (by decide +kernel)
theorem groupStats_258_65_37 : statsWU 258 65 37 = (254133, 36807958, 10760354, 6441320842) :=
  statsWU_of_cached (by decide) baseStats_65_37 plateStats_65_37 (by decide +kernel)

def baseRank_82_39 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1759 3556 5394) (quad 8984 12650 16393 21880)) (n (quad 27477 33185 40626 48208) (quad 55932 65375 74987 84769))) (n (n (quad 96253 107931 119804 133359) (quad 147130 161118 176765 192647)) (n (quad 208765 226516 244518 262772) (quad 282630 302752 323139 345098)))) (n (n (n (quad 367331 389839 413884 438210) (quad 462818 488925 515317 541995)) (n (quad 570131 598554 627265 657393) (quad 687808 718514 750593 782961))) (n (n (quad 815619 849609 883886 918456) (quad 954313 990459 1026897 1064581)) (n (quad 1102552 1140818 1180285 1220041) (quad 1260091 1301301 1342798 1384592))))) (n (n (n (n (quad 1427501 1470699 1514193 1558761) (quad 1603616 1648770 1694953 1741425)) (n (quad 1788195 1835953 1883998 1932344) (quad 1981633 2031211 2081089 2131869))) (n (n (quad 2182936 2234306 2286533 2339049) (quad 2391867 2445501 2499422 2553648)) (n (quad 2608645 2663931 2719521 2775841) (quad 2832448 2889362 2946961 3004849)))) (n (n (n (quad 3063043 3121881 3181006 3240440) (quad 3300473 3360795 3421425 3482613)) (n (quad 3544088 3605874 3668173 3730761) (quad 3793659 3857029 3920686 3984656))) (n (n (quad 4049053 4113739 4178737 4244121) (quad 4309792 4375778 4442105 4508721)) (n (quad 4575651 4642881 4710399 4778190) (quad 4846281 4914619 4983230 5052101)))))) (n (n (n (n (n (quad 5121219 5190571 5260145 5329929) (quad 5399911 5470080 5540425 5610935)) (n (quad 5681600 5752410 5823355 5894426) (quad 5965614 6036910 6108306 6179794))) (n (n (quad 6251366 6323015 6394734 6466516) (quad 6538355 6610245 6682180 6754155)) (n (quad 6826165 6898205 6970271 7042359) (quad 7114465 7186586 7258719 7330861)))) (n (n (n (quad 7403010 7475164 7547321 7619480) (quad 7691640 7763800 7835960 7908120)) (n (quad 7980280 8052440 8124600 8196760) (quad 8268920 8341080 8413240 8485400))) (quadraticTree 4 8557560 72160 0))) (quadraticTree 6 9712120 72160 0))) (quadraticTree 8 14330360 72160 0)) (quadraticTree 9 32803320 72160 0))
def tailRank_82_39 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49559 54282 59332) (quad 64724 70470 76586 83084))) (n (n (quad 89980 97286 105018 113188) (quad 121812 130902 140474 150540)) (n (quad 161116 172214 183850 196036) (quad 208788 222118 236042 250572))))) (n (n (n (n (quad 265724 281510 297946 315044) (quad 332820 351286 370458 390348)) (n (quad 410972 432342 454474 477380) (quad 501076 525574 550890 577036))) (n (n (quad 604028 631878 660602 690212) (quad 720724 752150 784506 817804)) (n (quad 852060 887286 923498 960708) (quad 998932 1038182 1078474 1119820)))) (n (n (n (quad 1162236 1205734 1250330 1296036) (quad 1342868 1390838 1439962 1490252)) (n (quad 1541724 1594390 1648266 1703364) (quad 1759700 1817286 1876138 1936268))) (n (n (quad 1997692 2060422 2124474 2189860) (quad 2256596 2324694 2394170 2465036)) (n (quad 2537308 2610998 2686121 2762690) (quad 2840719 2920221 3001210 3083699)))))) (n (n (n (n (n (quad 3167701 3253229 3340295 3428911) (quad 3519089 3610840 3704175 3799105)) (n (quad 3895640 3993790 4093565 4194974) (quad 4298026 4402730 4509094 4617126))) (n (n (quad 4726834 4838225 4951306 5066084) (quad 5182565 5300755 5420660 5542285)) (n (quad 5665635 5790715 5917529 6046081) (quad 6176375 6308414 6442201 6577739)))) (n (n (n (quad 6715030 6854076 6994879 7137440) (quad 7281760 7427840 7575680 7725280)) (n (quad 7876640 8029760 8184640 8341280) (quad 8499680 8659840 8821760 8985440))) (quadraticTree 4 9150880 167200 1760))) (quadraticTree 6 12037280 195360 1760))) (quadraticTree 8 28088480 308000 1760)) (quadraticTree 9 164382880 758560 1760))
theorem rank_eq_82_39 : buildWUTables 82 39 = (baseRank_82_39, tailRank_82_39) := by
  decide +kernel
private theorem baseStats_82_39 : tailBase 82 39 = (72160, 4142600, 3410300, 257617800) := by decide +kernel
private theorem plateStats_82_39 : tailPlate 82 39 = (1760, 95820) := by decide +kernel
theorem groupStats_233_82_39 : statsWU 233 82 39 = (339680, 46277000, 17974940, 7408828680) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_234_82_39 : statsWU 234 82 39 = (341440, 46688840, 18070760, 7505199240) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_235_82_39 : statsWU 235 82 39 = (343200, 47102440, 18166580, 7602395240) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_236_82_39 : statsWU 236 82 39 = (344960, 47517800, 18262400, 7700420200) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_237_82_39 : statsWU 237 82 39 = (346720, 47934920, 18358220, 7799277640) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_241_82_39 : statsWU 241 82 39 = (353760, 49621000, 18741500, 8203102600) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_246_82_39 : statsWU 246 82 39 = (362560, 51768200, 19220600, 8727037000) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_257_82_39 : statsWU 257 82 39 = (381920, 56646920, 20274620, 9956668040) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_258_82_39 : statsWU 258 82 39 = (383680, 57101000, 20370440, 10073820680) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_259_82_39 : statsWU 259 82 39 = (385440, 57556840, 20466260, 10191883240) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_260_82_39 : statsWU 260 82 39 = (387200, 58014440, 20562080, 10310859240) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_261_82_39 : statsWU 261 82 39 = (388960, 58473800, 20657900, 10430752200) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_262_82_39 : statsWU 262 82 39 = (390720, 58934920, 20753720, 10551565640) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_263_82_39 : statsWU 263 82 39 = (392480, 59397800, 20849540, 10673303080) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_266_82_39 : statsWU 266 82 39 = (397760, 60797000, 21137000, 11044094600) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_268_82_39 : statsWU 268 82 39 = (401280, 61738600, 21328640, 11295973480) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_271_82_39 : statsWU 271 82 39 = (406560, 63164200, 21616100, 11680889000) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_279_82_39 : statsWU 279 82 39 = (420640, 67043240, 22382660, 12749638440) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_280_82_39 : statsWU 280 82 39 = (422400, 67536040, 22478480, 12887622440) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_283_82_39 : statsWU 283 82 39 = (427680, 69025000, 22765940, 13307512680) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_284_82_39 : statsWU 284 82 39 = (429440, 69524840, 22861760, 13449467240) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_285_82_39 : statsWU 285 82 39 = (431200, 70026440, 22957580, 13592423240) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_286_82_39 : statsWU 286 82 39 = (432960, 70529800, 23053400, 13736384200) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_287_82_39 : statsWU 287 82 39 = (434720, 71034920, 23149220, 13881353640) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_288_82_39 : statsWU 288 82 39 = (436480, 71541800, 23245040, 14027335080) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_289_82_39 : statsWU 289 82 39 = (438240, 72050440, 23340860, 14174332040) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_290_82_39 : statsWU 290 82 39 = (440000, 72560840, 23436680, 14322348040) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_291_82_39 : statsWU 291 82 39 = (441760, 73073000, 23532500, 14471386600) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_292_82_39 : statsWU 292 82 39 = (443520, 73586920, 23628320, 14621451240) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_293_82_39 : statsWU 293 82 39 = (445280, 74102600, 23724140, 14772545480) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_295_82_39 : statsWU 295 82 39 = (448800, 75139240, 23915780, 15077836840) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)

def baseRank_83_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1805 3650 5535) (quad 9221 12984 16824 22458)) (n (quad 28203 34059 41699 49481) (quad 57405 67100 76965 87000))) (n (n (quad 98790 110775 122955 136871) (quad 151004 165354 181418 197718)) (n (quad 214254 232479 250956 269685) (quad 290075 310730 331650 354200)))) (n (n (n (quad 377025 400125 424821 449799) (quad 475059 501878 528983 556374)) (n (quad 585284 614481 643965 674926) (quad 706173 737708 770677 803932))) (n (n (quad 837475 872410 907630 943139) (quad 979997 1017140 1054572 1093311)) (n (quad 1132334 1171647 1212224 1253085) (quad 1294236 1336609 1379265 1422212))))) (n (n (n (n (quad 1466338 1510747 1555447 1601284) (quad 1647403 1693814 1741319 1789106)) (n (quad 1837185 1886316 1935728 1985433) (quad 2036147 2087142 2138430 2190685))) (n (n (quad 2243220 2296049 2349802 2403835) (quad 2458162 2513371 2568859 2624642)) (n (quad 2681264 2738165 2795361 2853354) (quad 2911625 2970192 3029513 3089112)))) (n (n (n (quad 3149007 3209614 3270498 3331679) (quad 3393529 3455656 3518080 3581131)) (n (quad 3644458 3708083 3772292 3836777) (quad 3901560 3966885 4032485 4098384))) (n (n (quad 4164782 4231455 4298427 4365856) (quad 4433559 4501562 4569979 4638670)) (n (quad 4707661 4777024 4846660 4916597) (quad 4986863 5057402 5128242 5199369)))))) (n (n (n (n (n (quad 5270769 5342429 5414336 5486477) (quad 5558840 5631413 5704184 5777142)) (n (quad 5850276 5923575 5997029 6070628) (quad 6144362 6218222 6292199 6366284))) (n (n (quad 6440469 6514746 6589107 6663545) (quad 6738053 6812624 6887252 6961931)) (n (quad 7036655 7111419 7186218 7261047) (quad 7335902 7410779 7485674 7560584)))) (n (n (n (quad 7635506 7710437 7785375 7860318) (quad 7935264 8010212 8085161 8160110)) (n (quad 8235059 8310008 8384957 8459906) (quad 8534855 8609804 8684753 8759702))) (quadraticTree 4 8834651 74949 0))) (quadraticTree 6 10033835 74949 0))) (quadraticTree 8 14830571 74949 0)) (quadraticTree 9 34017515 74949 0))
def tailRank_83_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64737 70492 76619 83132))) (n (n (quad 90045 97372 105128 113326) (quad 121981 131107 140718 150828)) (n (quad 161452 172603 184296 196545) (quad 209364 222767 236769 251383))))) (n (n (n (n (quad 266624 282506 299043 316249) (quad 334139 352726 372025 392050)) (n (quad 412815 434334 456622 479692) (quad 503559 528237 553740 580082))) (n (n (quad 607278 635341 664286 694127) (quad 724878 756553 789167 822733)) (n (quad 857266 892780 929289 966807) (quad 1005349 1044928 1085559 1127256)))) (n (n (n (quad 1170033 1213904 1258884 1304986) (quad 1352225 1400615 1450170 1500904)) (n (quad 1552832 1605967 1660324 1715917) (quad 1772760 1830867 1890253 1950931))) (n (n (quad 2012916 2076222 2140863 2206853) (quad 2274207 2342938 2413061 2484590)) (n (quad 2557539 2631922 2707754 2785048) (quad 2863819 2944081 3025848 3109134)))))) (n (n (n (n (n (quad 3193953 3280318 3368242 3457738) (quad 3548818 3641494 3735778 3831681)) (n (quad 3929214 4028388 4129213 4231699) (quad 4335856 4441693 4549219 4658443))) (n (n (quad 4769373 4882017 4996383 5112478) (quad 5230309 5349883 5471206 5594284)) (n (quad 5719123 5845728 5974104 6104256) (quad 6236188 6369904 6505408 6642703)))) (n (n (n (quad 6781792 6922678 7065363 7209849) (quad 7356138 7504231 7654129 7805833)) (n (quad 7959343 8114659 8271781 8430709) (quad 8591443 8753983 8918329 9084481))) (quadraticTree 4 9252439 169764 1806))) (quadraticTree 6 12185383 198660 1806))) (quadraticTree 8 28540519 314244 1806)) (quadraticTree 9 167934823 776580 1806))
theorem rank_eq_83_42 : buildWUTables 83 42 = (baseRank_83_42, tailRank_83_42) := by
  decide +kernel
private theorem baseStats_83_42 : tailBase 83 42 = (74949, 4356373, 3591231, 274254043) := by decide +kernel
private theorem plateStats_83_42 : tailPlate 83 42 = (1806, 99631) := by decide +kernel
theorem groupStats_246_83_42 : statsWU 246 83 42 = (371133, 53078641, 19930715, 8952889519) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_247_83_42 : statsWU 247 83 42 = (372939, 53524723, 20030346, 9063071773) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_248_83_42 : statsWU 248 83 42 = (374745, 53972611, 20129977, 9174147997) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_249_83_42 : statsWU 249 83 42 = (376551, 54422305, 20229608, 9286121803) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_250_83_42 : statsWU 250 83 42 = (378357, 54873805, 20329239, 9398996803) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_252_83_42 : statsWU 252 83 42 = (381969, 55782223, 20528501, 9627464833) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_254_83_42 : statsWU 254 83 42 = (385581, 56697865, 20727763, 9859580983) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_255_83_42 : statsWU 255 83 42 = (387387, 57158395, 20827394, 9977016133) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_256_83_42 : statsWU 256 83 42 = (389193, 57620731, 20927025, 10095374149) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_257_83_42 : statsWU 257 83 42 = (390999, 58084873, 21026656, 10214658643) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_258_83_42 : statsWU 258 83 42 = (392805, 58550821, 21126287, 10334873227) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_264_83_42 : statsWU 264 83 42 = (403641, 61384435, 21724073, 11075894893) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_265_83_42 : statsWU 265 83 42 = (405447, 61863025, 21823704, 11202721243) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_266_83_42 : statsWU 266 83 42 = (407253, 62343421, 21923335, 11330506579) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_268_83_42 : statsWU 268 83 42 = (410865, 63309631, 22122597, 11588968657) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_269_83_42 : statsWU 269 83 42 = (412671, 63795445, 22222228, 11719652623) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_270_83_42 : statsWU 270 83 42 = (414477, 64283065, 22321859, 11851310023) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_271_83_42 : statsWU 271 83 42 = (416283, 64772491, 22421490, 11983944469) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_272_83_42 : statsWU 272 83 42 = (418089, 65263723, 22521121, 12117559573) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_273_83_42 : statsWU 273 83 42 = (419895, 65756761, 22620752, 12252158947) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_274_83_42 : statsWU 274 83 42 = (421701, 66251605, 22720383, 12387746203) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_275_83_42 : statsWU 275 83 42 = (423507, 66748255, 22820014, 12524324953) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_276_83_42 : statsWU 276 83 42 = (425313, 67246711, 22919645, 12661898809) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_277_83_42 : statsWU 277 83 42 = (427119, 67746973, 23019276, 12800471383) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_278_83_42 : statsWU 278 83 42 = (428925, 68249041, 23118907, 12940046287) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_279_83_42 : statsWU 279 83 42 = (430731, 68752915, 23218538, 13080627133) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_280_83_42 : statsWU 280 83 42 = (432537, 69258595, 23318169, 13222217533) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_281_83_42 : statsWU 281 83 42 = (434343, 69766081, 23417800, 13364821099) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_282_83_42 : statsWU 282 83 42 = (436149, 70275373, 23517431, 13508441443) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_283_83_42 : statsWU 283 83 42 = (437955, 70786471, 23617062, 13653082177) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_285_83_42 : statsWU 285 83 42 = (441567, 71814085, 23816324, 13945439263) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_286_83_42 : statsWU 286 83 42 = (443373, 72330601, 23915955, 14093162839) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_287_83_42 : statsWU 287 83 42 = (445179, 72848923, 24015586, 14241921253) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_288_83_42 : statsWU 288 83 42 = (446985, 73369051, 24115217, 14391718117) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_289_83_42 : statsWU 289 83 42 = (448791, 73890985, 24214848, 14542557043) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_290_83_42 : statsWU 290 83 42 = (450597, 74414725, 24314479, 14694441643) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_291_83_42 : statsWU 291 83 42 = (452403, 74940271, 24414110, 14847375529) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)

def baseRank_84_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1848 3737 5666) (quad 9439 13291 17220 22986)) (n (quad 28866 34857 42675 50639) (quad 58745 68665 78760 89025))) (n (n (quad 101088 113352 125811 140049) (quad 154511 169190 185626 202306)) (n (quad 219222 237870 256779 275940) (quad 296805 317945 339350 362428)))) (n (n (n (quad 385792 409431 434709 460281) (quad 486135 513591 541346 569387)) (n (quad 598990 628894 659085 690795) (quad 722806 755104 788878 822953))) (n (n (quad 857315 893110 929206 965589) (quad 1003362 1041436 1079797 1119505)) (n (quad 1159514 1199810 1241410 1283311) (quad 1325499 1368948 1412698 1456735))))) (n (n (n (n (quad 1501990 1547546 1593389 1640407) (quad 1687726 1735332 1784070 1833109)) (n (quad 1882435 1932850 1983566 2034569) (quad 2086618 2138968 2191605 2245245))) (n (n (quad 2299186 2353414 2408602 2464091) (quad 2519867 2576560 2633554 2690835)) (n (quad 2748990 2807446 2866189 2925763) (quad 2985638 3045800 3106750 3168001)))) (n (n (n (quad 3229539 3291822 3354406 3417277) (quad 3480850 3544724 3608885 3673705)) (n (quad 3738826 3804234 3870258 3936583) (quad 4003195 4070380 4137866 4205639))) (n (n (quad 4273942 4342546 4411437 4480815) (quad 4550494 4620460 4690870 4761581)) (n (quad 4832579 4903978 4975678 5047665) (quad 5120010 5192656 5265589 5338837)))))) (n (n (n (n (n (quad 5412386 5486222 5560331 5634700) (quad 5709316 5784166 5859238 5934520)) (n (quad 6010000 6085667 6161510 6237518) (quad 6313681 6389989 6466432 6543001))) (n (n (quad 6619687 6696481 6773375 6850361) (quad 6927431 7004578 7081795 7159075)) (n (quad 7236412 7313800 7391233 7468706) (quad 7546214 7623752 7701316 7778902)))) (n (n (n (quad 7856506 7934125 8011756 8089396) (quad 8167043 8244695 8322350 8400007)) (n (quad 8477665 8555323 8632981 8710639) (quad 8788297 8865955 8943613 9021271))) (quadraticTree 4 9098929 77658 0))) (quadraticTree 6 10341457 77658 0))) (quadraticTree 8 15311569 77658 0)) (quadraticTree 9 35192017 77658 0))
def tailRank_84_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64739 70496 76626 83143))) (n (n (quad 90061 97395 105159 113367) (quad 122034 131174 140801 150930)) (n (quad 161575 172750 184470 196749) (quad 209601 223041 237083 251741))))) (n (n (n (n (quad 267030 282964 299557 316824) (quad 334779 353436 372810 392915)) (n (quad 413765 435375 457759 480931) (quad 504906 529698 555321 581790))) (n (n (quad 609119 637322 666414 696409) (quad 727321 759165 791955 825705)) (n (quad 860430 896144 932861 970596) (quad 1009363 1049176 1090050 1131999)))) (n (n (n (quad 1175037 1219179 1264439 1310831) (quad 1358370 1407070 1456945 1508010)) (n (quad 1560279 1613766 1668486 1724453) (quad 1781681 1840185 1899979 1961077))) (n (n (quad 2023494 2087244 2152341 2218800) (quad 2286635 2355860 2426490 2498539)) (n (quad 2572021 2646951 2723343 2801211) (quad 2880570 2961434 3043817 3127734)))))) (n (n (n (n (n (quad 3213199 3300226 3388829 3479021) (quad 3570815 3664224 3759260 3855935)) (n (quad 3954261 4054249 4155910 4259255) (quad 4364294 4471037 4579494 4689674))) (n (n (quad 4801586 4915239 5030641 5147800) (quad 5266724 5387420 5509895 5634156)) (n (quad 5760209 5888060 6017715 6149179) (quad 6282457 6417554 6554474 6693221)))) (n (n (n (quad 6833799 6976211 7120460 7266549) (quad 7414480 7564255 7715876 7869344)) (n (quad 8024660 8181825 8340839 8501702) (quad 8664414 8828975 8995385 9163644))) (quadraticTree 4 9333752 171957 1849))) (quadraticTree 6 12306944 201541 1849))) (quadraticTree 8 28933152 319877 1849)) (quadraticTree 9 171173024 793221 1849))
theorem rank_eq_84_45 : buildWUTables 84 45 = (baseRank_84_45, tailRank_84_45) := by
  decide +kernel
private theorem baseStats_84_45 : tailBase 84 45 = (77658, 4568879, 3766714, 291126899) := by decide +kernel
private theorem plateStats_84_45 : tailPlate 84 45 = (1849, 103243) := by decide +kernel
theorem groupStats_279_84_45 : statsWU 279 84 45 = (440062, 70345205, 24002342, 13389675873) :=
  statsWU_of_cached (by decide) baseStats_84_45 plateStats_84_45 (by decide +kernel)
theorem groupStats_280_84_45 : statsWU 280 84 45 = (441911, 70862925, 24105585, 13534637473) :=
  statsWU_of_cached (by decide) baseStats_84_45 plateStats_84_45 (by decide +kernel)
theorem groupStats_281_84_45 : statsWU 281 84 45 = (443760, 71382494, 24208828, 13680636362) :=
  statsWU_of_cached (by decide) baseStats_84_45 plateStats_84_45 (by decide +kernel)
theorem groupStats_282_84_45 : statsWU 282 84 45 = (445609, 71903912, 24312071, 13827676238) :=
  statsWU_of_cached (by decide) baseStats_84_45 plateStats_84_45 (by decide +kernel)
theorem groupStats_283_84_45 : statsWU 283 84 45 = (447458, 72427179, 24415314, 13975760799) :=
  statsWU_of_cached (by decide) baseStats_84_45 plateStats_84_45 (by decide +kernel)
theorem groupStats_284_84_45 : statsWU 284 84 45 = (449307, 72952295, 24518557, 14124893743) :=
  statsWU_of_cached (by decide) baseStats_84_45 plateStats_84_45 (by decide +kernel)
theorem groupStats_285_84_45 : statsWU 285 84 45 = (451156, 73479260, 24621800, 14275078768) :=
  statsWU_of_cached (by decide) baseStats_84_45 plateStats_84_45 (by decide +kernel)

def baseRank_102_50 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2702 5453 8254) (quad 13752 19346 25037 33417)) (n (quad 41937 50598 61937 73457) (quad 85159 99525 114110 128915))) (n (n (quad 146367 164073 182034 202622) (quad 223496 244657 268422 292502)) (n (quad 316898 343872 371187 398844) (quad 429050 459620 490555 524007)))) (n (n (n (quad 557843 592064 628767 665871) (quad 703377 743327 783692 824473)) (n (quad 867657 911267 955304 1001700) (quad 1048530 1095795 1145372 1195388))) (n (n (quad 1245844 1298562 1351721 1405322) (quad 1461133 1517385 1574081 1632933)) (n (quad 1692227 1751965 1813807 1876090) (quad 1938819 2003598 2068819 2134486))))) (n (n (n (n (quad 2202151 2270257 2338811 2409309) (quad 2480249 2551637 2624917 2698638)) (n (quad 2772809 2848818 2925269 3002170) (quad 3080857 3159985 3239565 3320877))) (n (n (quad 3402631 3484837 3568723 3653050) (quad 3737831 3824238 3911087 3998390)) (n (quad 4087267 4176585 4266359 4357653) (quad 4449389 4541581 4635241 4729342)))) (n (n (n (quad 4823901 4919874 5016289 5113162) (quad 5211397 5310073 5409209 5509653)) (n (quad 5610539 5711885 5814487 5917530) (quad 6021035 6125742 6230891 6336502))) (n (n (quad 6443263 6550465 6658131 6766893) (quad 6876097 6985765 7096477 7207630)) (n (quad 7319249 7431858 7544909 7658426) (quad 7772881 7887777 8003141 8119389)))))) (n (n (n (n (n (quad 8236079 8353237 8471227 8589658) (quad 8708559 8828238 8948359 9068950)) (n (quad 9190267 9312025 9434255 9557157) (quad 9680501 9804317 9928753 10053630))) (n (n (quad 10178981 10304898 10431257 10558090) (quad 10685437 10813225 10941489 11070213)) (n (quad 11199379 11329021 11459071 11589563) (quad 11720480 11851805 11983522 12115615)))) (n (n (n (quad 12248068 12380866 12513994 12647437) (quad 12781181 12915212 13049516 13184080)) (n (quad 13318891 13453936 13589203 13724680) (quad 13860355 13996217 14132255 14268458))) (n (n (quad 14404816 14541319 14677957 14814721) (quad 14951602 15088591 15225680 15362861)) (n (quad 15500126 15637468 15774880 15912355) (quad 16049887 16187470 16325098 16462766))))) (n (n (n (n (quad 16600469 16738202 16875961 17013742) (quad 17151541 17289355 17427181 17565016)) (n (quad 17702858 17840705 17978555 18116407) (quad 18254260 18392113 18529966 18667819))) (quadraticTree 4 18805672 137853 0)) (quadraticTree 5 21011320 137853 0)))) (quadraticTree 8 25422616 137853 0)) (quadraticTree 9 60712984 137853 0))
def tailRank_102_50 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122264 131496 141238 151509)) (n (quad 162325 173704 185663 198220) (quad 211391 225195 239648 254768))))) (n (n (n (n (quad 270572 287078 304302 322263) (quad 340977 360462 380735 401814)) (n (quad 423715 446457 470056 494530) (quad 519896 546172 573374 601521))) (n (n (quad 630629 660716 691799 723896) (quad 757023 791199 826440 862764)) (n (quad 900188 938730 978406 1019235) (quad 1061233 1104418 1148807 1194418)))) (n (n (n (quad 1241267 1289373 1338752 1389422) (quad 1441400 1494704 1549350 1605357)) (n (quad 1662741 1721520 1781711 1843332) (quad 1906399 1970931 2036944 2104456))) (n (n (quad 2173484 2244046 2316158 2389839) (quad 2465105 2541974 2620463 2700590)) (n (quad 2782371 2865825 2950968 3037818) (quad 3126392 3216708 3308782 3402633)))))) (n (n (n (n (n (quad 3498277 3595732 3695015 3796144) (quad 3899135 4004007 4110776 4219460)) (n (quad 4330076 4442642 4557174 4673691) (quad 4792209 4912746 5035319 5159946))) (n (n (quad 5286643 5415429 5546320 5679334) (quad 5814488 5951800 6091286 6232965)) (n (quad 6376853 6522968 6671327 6821947) (quad 6974845 7130038 7287542 7447373)))) (n (n (n (quad 7609547 7774079 7940984 8110277) (quad 8281972 8456083 8632624 8811608)) (n (quad 8993048 9176957 9363347 9552230) (quad 9743618 9937522 10133953 10332922))) (n (n (quad 10534439 10738514 10945157 11154377) (quad 11366183 11580584 11797588 12017203)) (n (quad 12239437 12464297 12691790 12921923) (quad 13154702 13390133 13628222 13868974))))) (n (n (n (n (quad 14112394 14358487 14607257 14858708) (quad 15112844 15369668 15629183 15891392)) (n (quad 16156297 16423900 16694203 16967207) (quad 17242913 17521322 17802434 18086249))) (quadraticTree 4 18372767 289221 2703)) (quadraticTree 5 23324663 332469 2703)))) (quadraticTree 8 35304359 418965 2703)) (quadraticTree 9 230785319 1110933 2703))
theorem rank_eq_102_50 : buildWUTables 102 50 = (baseRank_102_50, tailRank_102_50) := by
  decide +kernel
private theorem baseStats_102_50 : tailBase 102 50 = (137853, 9867752, 8131576, 764590402) := by decide +kernel
private theorem plateStats_102_50 : tailPlate 102 50 = (2703, 183328) := by decide +kernel
theorem groupStats_295_102_50 : statsWU 295 102 50 = (662235, 113957579, 43697208, 23071014109) :=
  statsWU_of_cached (by decide) baseStats_102_50 plateStats_102_50 (by decide +kernel)
theorem groupStats_303_102_50 : statsWU 303 102 50 = (683859, 120433967, 45163832, 25010805841) :=
  statsWU_of_cached (by decide) baseStats_102_50 plateStats_102_50 (by decide +kernel)
theorem groupStats_304_102_50 : statsWU 304 102 50 = (686562, 121255679, 45347160, 25260606289) :=
  statsWU_of_cached (by decide) baseStats_102_50 plateStats_102_50 (by decide +kernel)

def baseRank_103_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2755 5560 8415) (quad 14021 19724 25524 34068)) (n (quad 42753 51579 63139 74881) (quad 86805 101450 116315 131400))) (n (n (quad 149190 167235 185535 206521) (quad 227794 249354 273578 298118)) (n (quad 322974 350469 378306 406485) (quad 437275 468430 499950 534050)))) (n (n (n (quad 568535 603405 640821 678639) (quad 716859 757588 798733 840294)) (n (quad 884324 928781 973665 1020975) (quad 1068720 1116900 1167460 1218460))) (n (n (quad 1269900 1323671 1377884 1432539) (quad 1489473 1546849 1604667 1664712)) (n (quad 1725198 1786127 1849230 1912774) (quad 1976761 2042870 2109419 2176412))))) (n (n (n (n (quad 2245474 2314976 2384922 2456885) (quad 2529287 2602134 2676945 2752195)) (n (quad 2827890 2905497 2983542 3062033) (quad 3142383 3223171 3304405 3387446))) (n (n (quad 3470924 3554849 3640528 3726644) (quad 3813207 3901472 3990173 4079322)) (n (quad 4170120 4261354 4353036 4446315) (quad 4540029 4634192 4729899 4826041)))) (n (n (n (quad 4922632 5020715 5119232 5218199) (quad 5318605 5419445 5520735 5623412)) (n (quad 5726522 5830083 5934978 6040306) (quad 6146085 6253146 6360639 6468584))) (n (n (quad 6577758 6687364 6797422 6908657) (quad 7020323 7132442 7245685 7359359)) (n (quad 7473486 7588685 7704314 7820397) (quad 7937499 8055031 8173017 8291970)))))) (n (n (n (n (n (quad 8411352 8531189 8651940 8773120) (quad 8894755 9017252 9140177 9263558)) (n (quad 9387748 9512366 9637440 9763271) (quad 9889529 10016244 10143663 10271509))) (n (n (quad 10399812 10528767 10658148 10787987) (quad 10918425 11049289 11180611 11312480)) (n (quad 11444774 11577527 11710774 11844446) (quad 11978577 12113150 12248148 12383554)))) (n (n (n (quad 12519352 12655526 12792060 12928939) (quad 13066148 13203672 13341497 13479609)) (n (quad 13617994 13756639 13895531 14034657) (quad 14174005 14313563 14453319 14593262))) (n (n (quad 14733381 14873665 15014104 15154688) (quad 15295407 15436252 15577214 15718284)) (n (quad 15859454 16000716 16142062 16283485) (quad 16424978 16566534 16708147 16849811))))) (n (n (n (n (quad 16991520 17133269 17275053 17416867) (quad 17558707 17700569 17842449 17984344)) (n (quad 18126251 18268167 18410090 18552018) (quad 18693949 18835882 18977816 19119750))) (quadraticTree 4 19261684 141934 0)) (quadraticTree 5 21532628 141934 0)))) (quadraticTree 8 26074516 141934 0)) (quadraticTree 9 62409620 141934 0))
def tailRank_103_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131498 141243 151517)) (n (quad 162338 173723 185690 198256) (quad 211439 225256 239725 254863))))) (n (n (n (n (quad 270688 287217 304468 322458) (quad 341205 360726 381039 402161)) (n (quad 424110 446903 470558 495092) (quad 520523 546868 574145 602371))) (n (n (quad 631564 661741 692920 725118) (quad 758353 792642 828003 864453)) (n (quad 902010 940691 980514 1021496) (quad 1063655 1107008 1151573 1197367)))) (n (n (n (quad 1244408 1292713 1342300 1393186) (quad 1445389 1498926 1553815 1610073)) (n (quad 1667718 1726767 1787238 1849148) (quad 1912515 1977356 2043689 2111531))) (n (n (quad 2180900 2251813 2324288 2398342) (quad 2473993 2551258 2630155 2710701)) (n (quad 2792914 2876811 2962410 3049728) (quad 3138783 3229592 3322173 3416543)))))) (n (n (n (n (n (quad 3512720 3610721 3710564 3812266) (quad 3915845 4021318 4128703 4238017)) (n (quad 4349278 4462503 4577710 4694916) (quad 4814139 4935396 5058705 5184083))) (n (n (quad 5311548 5441117 5572808 5706638) (quad 5842625 5980786 6121139 6263701)) (n (quad 6408490 6555523 6704818 6856392) (quad 7010263 7166448 7324964 7485828)))) (n (n (n (quad 7649056 7814664 7982668 8153083) (quad 8325924 8501206 8678943 8859149)) (n (quad 9041838 9227023 9414717 9604933) (quad 9797683 9992979 10190833 10391256))) (n (n (quad 10594259 10799853 11008048 11218854) (quad 11432281 11648338 11867034 12088378)) (n (quad 12312378 12539042 12768378 13000393) (quad 13235094 13472488 13712581 13955379))))) (n (n (n (n (quad 14200888 14449113 14700059 14953731) (quad 15210133 15469269 15731143 15995758)) (n (quad 16263117 16533223 16806078 17081684) (quad 17360043 17641156 17925024 18211648))) (quadraticTree 4 18501028 292136 2756)) (quadraticTree 5 23505924 336232 2756)))) (quadraticTree 8 35632324 424424 2756)) (quadraticTree 9 234240708 1129960 2756))
theorem rank_eq_103_53 : buildWUTables 103 53 = (baseRank_103_53, tailRank_103_53) := by
  decide +kernel
private theorem baseStats_103_53 : tailBase 103 53 = (141934, 10260588, 8456786, 802879298) := by decide +kernel
private theorem plateStats_103_53 : tailPlate 103 53 = (2756, 188786) := by decide +kernel
theorem groupStats_278_103_53 : statsWU 278 103 53 = (626990, 102663756, 41683122, 19657733602) :=
  statsWU_of_cached (by decide) baseStats_103_53 plateStats_103_53 (by decide +kernel)
theorem groupStats_279_103_53 : statsWU 279 103 53 = (629746, 103432680, 41871908, 19872263398) :=
  statsWU_of_cached (by decide) baseStats_103_53 plateStats_103_53 (by decide +kernel)

end Koala7000.Anchor25QCert
