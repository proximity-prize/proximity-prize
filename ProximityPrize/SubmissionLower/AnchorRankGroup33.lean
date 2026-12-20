import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_42_19 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 479 976 1494) (quad 2484 3510 4573 6100)) (n (quad 7677 9305 11386 13528) (quad 15732 18375 21087 23869))) (n (n (quad 27073 30351 33704 37459) (quad 41290 45199 49488 53855)) (n (quad 58301 63106 67988 72952) (quad 78250 83627 89085 94856)))) (n (n (n (quad 100704 106636 112856 119155) (quad 125537 132186 138912 145724)) (n (quad 152778 159911 167129 174568) (quad 182084 189688 197488 205367))) (n (n (quad 213333 221474 229692 238000) (quad 246458 254995 263621 272376)) (n (quad 281208 290132 299160 308267) (quad 317465 326746 336105 345534))))) (n (n (n (n (quad 355046 364615 374254 383956) (quad 393715 403525 413380 423275)) (n (quad 433205 443165 453151 463159) (quad 473185 483226 493279 503341))) (n (n (quad 513410 523484 533561 543640) (quad 553720 563800 573880 583960)) (n (quad 594040 604120 614200 624280) (quad 634360 644440 654520 664600)))) (quadraticTree 5 674680 10080 0))) (quadraticTree 7 997240 10080 0)) (quadraticTree 8 2287480 10080 0)) (quadraticTree 9 4867960 10080 0))
def tailRank_42_19 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4185 4947 5806)) (n (quad 6770 7845 9040 10360) (quad 11815 13410 15154 17053)))) (n (n (n (quad 19116 21348 23759 26354) (quad 29142 32129 35324 38732)) (n (quad 42363 46222 50318 54657) (quad 59248 64096 69211 74598))) (n (n (quad 80266 86221 92472 99024) (quad 105887 113066 120570 128405)) (n (quad 136580 145100 153975 163210) (quad 172814 182793 193155 203906))))) (n (n (n (n (quad 215054 226605 238566 250944) (quad 263745 276975 290640 304745)) (n (quad 319295 334295 349749 365661) (quad 382035 398874 416181 433959))) (n (n (quad 452210 470936 490139 509820) (quad 529980 550620 571740 593340)) (n (quad 615420 637980 661020 684540) (quad 708540 733020 757980 783420)))) (quadraticTree 5 809340 26400 480))) (quadraticTree 7 1892220 41760 480)) (quadraticTree 8 11138940 103200 480)) (quadraticTree 9 53225340 226080 480))
theorem rank_eq_42_19 : buildWUTables 42 19 = (baseRank_42_19, tailRank_42_19) := by
  decide +kernel
private theorem baseStats_42_19 : tailBase 42 19 = (10080, 293000, 240550, 9257800) := by decide +kernel
private theorem plateStats_42_19 : tailPlate 42 19 = (480, 13310) := by decide +kernel
theorem groupStats_165_42_19 : statsWU 165 42 19 = (69600, 6453320, 1890990, 723110920) :=
  statsWU_of_cached (by decide) baseStats_42_19 plateStats_42_19 (by decide +kernel)
theorem groupStats_166_42_19 : statsWU 166 42 19 = (70080, 6533000, 1904300, 736337800) :=
  statsWU_of_cached (by decide) baseStats_42_19 plateStats_42_19 (by decide +kernel)
theorem groupStats_167_42_19 : statsWU 167 42 19 = (70560, 6613160, 1917610, 749724520) :=
  statsWU_of_cached (by decide) baseStats_42_19 plateStats_42_19 (by decide +kernel)
theorem groupStats_168_42_19 : statsWU 168 42 19 = (71040, 6693800, 1930920, 763272040) :=
  statsWU_of_cached (by decide) baseStats_42_19 plateStats_42_19 (by decide +kernel)
theorem groupStats_174_42_19 : statsWU 174 42 19 = (73920, 7187720, 2010780, 847987720) :=
  statsWU_of_cached (by decide) baseStats_42_19 plateStats_42_19 (by decide +kernel)
theorem groupStats_177_42_19 : statsWU 177 42 19 = (75360, 7441160, 2050710, 892594120) :=
  statsWU_of_cached (by decide) baseStats_42_19 plateStats_42_19 (by decide +kernel)
theorem groupStats_178_42_19 : statsWU 178 42 19 = (75840, 7526600, 2064020, 907802440) :=
  statsWU_of_cached (by decide) baseStats_42_19 plateStats_42_19 (by decide +kernel)
theorem groupStats_179_42_19 : statsWU 179 42 19 = (76320, 7612520, 2077330, 923182120) :=
  statsWU_of_cached (by decide) baseStats_42_19 plateStats_42_19 (by decide +kernel)
theorem groupStats_180_42_19 : statsWU 180 42 19 = (76800, 7698920, 2090640, 938734120) :=
  statsWU_of_cached (by decide) baseStats_42_19 plateStats_42_19 (by decide +kernel)
theorem groupStats_181_42_19 : statsWU 181 42 19 = (77280, 7785800, 2103950, 954459400) :=
  statsWU_of_cached (by decide) baseStats_42_19 plateStats_42_19 (by decide +kernel)

def baseRank_43_22 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 505 1030 1575) (quad 2621 3704 4824 6438)) (n (quad 8103 9819 12019 14281) (quad 16605 19400 22265 25200))) (n (n (quad 28590 32055 35595 39571) (quad 43624 47754 52298 56919)) (n (quad 61617 66707 71873 77117) (quad 82730 88419 94186 100300)))) (n (n (n (quad 106489 112757 119349 126016) (quad 132762 139810 146932 154134)) (n (quad 161615 169170 176805 184697) (quad 192662 200708 208988 217341))) (n (n (quad 225775 234421 243139 251939) (quad 260928 269989 279132 288442)) (n (quad 297823 307287 316895 326574) (quad 336336 346220 356174 366212))))) (n (n (n (n (quad 376349 386556 396847 407215) (quad 417653 428154 438712 449321)) (n (quad 459975 470669 481398 492157) (quad 502942 513749 524574 535414))) (n (n (quad 546266 557127 567995 578868) (quad 589744 600622 611501 622380)) (n (quad 633259 644138 655017 665896) (quad 676775 687654 698533 709412)))) (quadraticTree 5 720291 10879 0))) (quadraticTree 7 1068419 10879 0)) (quadraticTree 8 2460931 10879 0)) (quadraticTree 9 5245955 10879 0))
def tailRank_43_22 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5813)) (n (quad 6783 7867 9073 10408) (quad 11880 13496 15264 17191)))) (n (n (n (quad 19285 21553 24003 26642) (quad 29478 32518 35770 39241)) (n (quad 42939 46871 51045 55468) (quad 60148 65092 70308 75803))) (n (n (quad 81585 87661 94039 100726) (quad 107730 115058 122718 130717)) (n (quad 139063 147763 156825 166256) (quad 176064 186256 196840 207823))))) (n (n (n (n (quad 219213 231017 243243 255898) (quad 268989 282523 296506 310944)) (n (quad 325843 341208 357044 373356) (quad 390148 407424 425188 443443))) (n (n (quad 462192 481438 501183 521429) (quad 542178 563431 585189 607453)) (n (quad 630223 653499 677281 701569) (quad 726363 751663 777469 803781)))) (quadraticTree 5 830599 27324 506))) (quadraticTree 7 1955943 43516 506)) (quadraticTree 8 11638759 108284 506)) (quadraticTree 9 55875303 237820 506))
theorem rank_eq_43_22 : buildWUTables 43 22 = (baseRank_43_22, tailRank_43_22) := by
  decide +kernel
private theorem baseStats_43_22 : tailBase 43 22 = (10879, 324093, 267421, 10489633) := by decide +kernel
private theorem plateStats_43_22 : tailPlate 43 22 = (506, 14421) := by decide +kernel
theorem groupStats_179_43_22 : statsWU 179 43 22 = (80201, 8018835, 2243098, 973025603) :=
  statsWU_of_cached (by decide) baseStats_43_22 plateStats_43_22 (by decide +kernel)
theorem groupStats_180_43_22 : statsWU 180 43 22 = (80707, 8109915, 2257519, 989420003) :=
  statsWU_of_cached (by decide) baseStats_43_22 plateStats_43_22 (by decide +kernel)
theorem groupStats_181_43_22 : statsWU 181 43 22 = (81213, 8201501, 2271940, 1005997069) :=
  statsWU_of_cached (by decide) baseStats_43_22 plateStats_43_22 (by decide +kernel)

def baseRank_61_27 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 979 1984 3021) (quad 5027 7088 9205 12283)) (n (quad 15438 18674 22857 27139) (quad 31522 36837 42269 47820))) (n (n (quad 54285 60882 67613 75237) (quad 83005 90919 99702 108638)) (n (quad 117729 127662 137754 148007) (quad 159072 170300 181693 193868)))) (n (n (n (quad 206208 218718 231977 245405) (quad 259004 273322 287808 302470)) (n (quad 317815 333332 349023 365367) (quad 381880 398572 415880 433361))) (n (n (quad 451019 469263 487677 506273) (quad 525418 544737 564236 584254)) (n (quad 604443 624817 645673 666704) (quad 687918 709584 731422 753448))))) (n (n (n (n (quad 775889 798506 821309 844497) (quad 867858 891410 915310 939387)) (n (quad 963653 988237 1012995 1037947) (quad 1063180 1088591 1114194 1140048))) (n (n (quad 1166077 1192303 1218743 1245362) (quad 1272176 1299174 1326349 1353689)) (n (quad 1381212 1408882 1436716 1464704) (quad 1492838 1521107 1549530 1578070)))) (n (n (n (quad 1606745 1635546 1664464 1693490) (quad 1722616 1751834 1781136 1810515)) (n (quad 1839964 1869476 1899045 1928665) (quad 1958330 1988035 2017775 2047545))) (n (n (quad 2077341 2107159 2136995 2166846) (quad 2196709 2226581 2256460 2286344)) (n (quad 2316231 2346120 2376010 2405900) (quad 2435790 2465680 2495570 2525460)))))) (quadraticTree 7 2555350 29890 0)) (quadraticTree 8 6381270 29890 0)) (quadraticTree 9 14033110 29890 0))
def tailRank_61_27 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13584 15397 17383)))) (n (n (n (quad 19553 21915 24481 27259) (quad 30261 33495 36974 40705)) (n (quad 44702 48972 53529 58380) (quad 63539 69013 74816 80955))) (n (n (quad 87444 94290 101507 109102) (quad 117089 125475 134274 143493)) (n (quad 153146 163240 173789 184800) (quad 196287 208257 220724 233695))))) (n (n (n (n (quad 247184 261198 275751 290850) (quad 306509 322735 339542 356937)) (n (quad 374934 393540 412769 432628) (quad 453131 474285 496104 518595))) (n (n (quad 541772 565642 590219 615510) (quad 641529 668283 695785 724043)) (n (quad 753069 782871 813461 844847) (quad 877040 910049 943884 978554)))) (n (n (n (quad 1014069 1050438 1087670 1125774) (quad 1164758 1204630 1245398 1287069)) (n (quad 1329650 1373148 1417569 1462919) (quad 1509204 1556429 1604599 1653719))) (n (n (quad 1703793 1754825 1806819 1859778) (quad 1913705 1968603 2024474 2081320)) (n (quad 2139143 2197944 2257724 2318484) (quad 2380224 2442944 2506644 2571324)))))) (quadraticTree 7 2636984 66640 980)) (quadraticTree 8 19132344 192080 980)) (quadraticTree 9 100292024 442960 980))
theorem rank_eq_61_27 : buildWUTables 61 27 = (baseRank_61_27, tailRank_61_27) := by
  decide +kernel
private theorem baseStats_61_27 : tailBase 61 27 = (29890, 1270570, 1039808, 58599100) := by decide +kernel
private theorem plateStats_61_27 : tailPlate 61 27 = (980, 39466) := by decide +kernel
theorem groupStats_141_61_27 : statsWU 141 61 27 = (109270, 9287950, 4236554, 911748880) :=
  statsWU_of_cached (by decide) baseStats_61_27 plateStats_61_27 (by decide +kernel)
theorem groupStats_142_61_27 : statsWU 142 61 27 = (110250, 9427110, 4276020, 931509600) :=
  statsWU_of_cached (by decide) baseStats_61_27 plateStats_61_27 (by decide +kernel)
theorem groupStats_143_61_27 : statsWU 143 61 27 = (111230, 9567250, 4315486, 951549620) :=
  statsWU_of_cached (by decide) baseStats_61_27 plateStats_61_27 (by decide +kernel)
theorem groupStats_144_61_27 : statsWU 144 61 27 = (112210, 9708370, 4354952, 971870900) :=
  statsWU_of_cached (by decide) baseStats_61_27 plateStats_61_27 (by decide +kernel)
theorem groupStats_145_61_27 : statsWU 145 61 27 = (113190, 9850470, 4394418, 992475400) :=
  statsWU_of_cached (by decide) baseStats_61_27 plateStats_61_27 (by decide +kernel)
theorem groupStats_146_61_27 : statsWU 146 61 27 = (114170, 9993550, 4433884, 1013365080) :=
  statsWU_of_cached (by decide) baseStats_61_27 plateStats_61_27 (by decide +kernel)
theorem groupStats_168_61_27 : statsWU 168 61 27 = (135730, 13389250, 5302136, 1549055620) :=
  statsWU_of_cached (by decide) baseStats_61_27 plateStats_61_27 (by decide +kernel)
theorem groupStats_169_61_27 : statsWU 169 61 27 = (136710, 13554870, 5341602, 1577045400) :=
  statsWU_of_cached (by decide) baseStats_61_27 plateStats_61_27 (by decide +kernel)
theorem groupStats_219_61_27 : statsWU 219 61 27 = (185710, 23085370, 7314902, 3440931900) :=
  statsWU_of_cached (by decide) baseStats_61_27 plateStats_61_27 (by decide +kernel)
theorem groupStats_227_61_27 : statsWU 227 61 27 = (193550, 24837610, 7630630, 3832598700) :=
  statsWU_of_cached (by decide) baseStats_61_27 plateStats_61_27 (by decide +kernel)

def baseRank_62_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1022 2073 3154) (quad 5252 7406 9617 12837)) (n (quad 16137 19518 23897 28377) (quad 32959 38525 44210 50015))) (n (n (quad 56787 63693 70734 78722) (quad 86856 95137 104342 113702)) (n (quad 123218 133632 144207 154944) (quad 166550 178320 190255 203027)))) (n (n (n (quad 215964 229067 242975 257047) (quad 271287 286298 301474 316818)) (n (quad 332901 349148 365565 382687) (quad 399974 417431 435561 453855))) (n (n (quad 472321 491426 510696 530138) (quad 550187 570400 590787 611747)) (n (quad 632872 654171 676011 698015) (quad 720195 742882 765734 788762))))) (n (n (n (n (quad 812265 835932 859777 884063) (quad 908514 933143 958181 983383)) (n (quad 1008765 1034522 1060444 1086546) (quad 1112991 1139600 1166391 1193491))) (n (n (quad 1220756 1248203 1275927 1303815) (quad 1331887 1360202 1388682 1417346)) (n (quad 1446221 1475260 1504485 1533887) (quad 1563454 1593207 1623105 1653168)))) (n (n (n (quad 1683386 1713749 1744247 1774871) (quad 1805612 1836461 1867410 1898451)) (n (quad 1929576 1960778 1992050 2023385) (quad 2054777 2086220 2117708 2149236))) (n (n (quad 2180799 2212392 2244011 2275652) (quad 2307311 2338985 2370671 2402366)) (n (quad 2434068 2465775 2497485 2529197) (quad 2560910 2592623 2624336 2656049)))))) (quadraticTree 7 2687762 31713 0)) (quadraticTree 8 6747026 31713 0)) (quadraticTree 9 14865554 31713 0))
def tailRank_62_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19568 21942 24523 27323) (quad 30351 33619 37137 40916)) (n (quad 44966 49299 53924 58853) (quad 64096 69664 75567 81817))) (n (n (quad 88423 95397 102749 110490) (quad 118630 127181 136152 145555)) (n (quad 155400 165698 176459 187695) (quad 199415 211631 224353 237592))))) (n (n (n (n (quad 251358 265663 280516 295929) (quad 311912 328476 345631 363389)) (n (quad 381759 400753 420381 440654) (quad 461582 483177 505448 528407))) (n (n (quad 552064 576430 601515 627331) (quad 653887 681195 709265 738108)) (n (quad 767734 798155 829380 861421) (quad 894288 927992 962543 997952)))) (n (n (n (quad 1034229 1071384 1109427 1148367) (quad 1188213 1228974 1270658 1313273)) (n (quad 1356827 1401327 1446780 1493193) (quad 1540572 1588923 1638252 1688564))) (n (n (quad 1739864 1792157 1845447 1899738) (quad 1955034 2011338 2068653 2126982)) (n (quad 2186327 2246690 2308073 2370477) (quad 2433903 2498352 2563824 2630319)))))) (quadraticTree 7 2697837 68541 1023)) (quadraticTree 8 19786029 199485 1023)) (quadraticTree 9 104244909 461373 1023))
theorem rank_eq_62_30 : buildWUTables 62 30 = (baseRank_62_30, tailRank_62_30) := by
  decide +kernel
private theorem baseStats_62_30 : tailBase 62 30 = (31713, 1371502, 1130446, 64316692) := by decide +kernel
private theorem plateStats_62_30 : tailPlate 62 30 = (1023, 42098) := by decide +kernel
theorem groupStats_141_62_30 : statsWU 141 62 30 = (113553, 9678262, 4498286, 951094012) :=
  statsWU_of_cached (by decide) baseStats_62_30 plateStats_62_30 (by decide +kernel)
theorem groupStats_142_62_30 : statsWU 142 62 30 = (114576, 9823528, 4540384, 971721784) :=
  statsWU_of_cached (by decide) baseStats_62_30 plateStats_62_30 (by decide +kernel)
theorem groupStats_143_62_30 : statsWU 143 62 30 = (115599, 9969817, 4582482, 992641111) :=
  statsWU_of_cached (by decide) baseStats_62_30 plateStats_62_30 (by decide +kernel)
theorem groupStats_144_62_30 : statsWU 144 62 30 = (116622, 10117129, 4624580, 1013854039) :=
  statsWU_of_cached (by decide) baseStats_62_30 plateStats_62_30 (by decide +kernel)
theorem groupStats_145_62_30 : statsWU 145 62 30 = (117645, 10265464, 4666678, 1035362614) :=
  statsWU_of_cached (by decide) baseStats_62_30 plateStats_62_30 (by decide +kernel)
theorem groupStats_146_62_30 : statsWU 146 62 30 = (118668, 10414822, 4708776, 1057168882) :=
  statsWU_of_cached (by decide) baseStats_62_30 plateStats_62_30 (by decide +kernel)
theorem groupStats_226_62_30 : statsWU 226 62 30 = (200508, 25677982, 8076616, 3947389402) :=
  statsWU_of_cached (by decide) baseStats_62_30 plateStats_62_30 (by decide +kernel)
theorem groupStats_227_62_30 : statsWU 227 62 30 = (201531, 25910203, 8118714, 4000103569) :=
  statsWU_of_cached (by decide) baseStats_62_30 plateStats_62_30 (by decide +kernel)
theorem groupStats_228_62_30 : statsWU 228 62 30 = (202554, 26143447, 8160812, 4053283201) :=
  statsWU_of_cached (by decide) baseStats_62_30 plateStats_62_30 (by decide +kernel)
theorem groupStats_229_62_30 : statsWU 229 62 30 = (203577, 26377714, 8202910, 4106930344) :=
  statsWU_of_cached (by decide) baseStats_62_30 plateStats_62_30 (by decide +kernel)
theorem groupStats_230_62_30 : statsWU 230 62 30 = (204600, 26613004, 8245008, 4161047044) :=
  statsWU_of_cached (by decide) baseStats_62_30 plateStats_62_30 (by decide +kernel)
theorem groupStats_242_62_30 : statsWU 242 62 30 = (216876, 29516278, 8750184, 4847817634) :=
  statsWU_of_cached (by decide) baseStats_62_30 plateStats_62_30 (by decide +kernel)
theorem groupStats_245_62_30 : statsWU 245 62 30 = (219945, 30265114, 8876478, 5030535664) :=
  statsWU_of_cached (by decide) baseStats_62_30 plateStats_62_30 (by decide +kernel)
theorem groupStats_246_62_30 : statsWU 246 62 30 = (220968, 30516772, 8918576, 5092443532) :=
  statsWU_of_cached (by decide) baseStats_62_30 plateStats_62_30 (by decide +kernel)

def baseRank_63_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1055 2140 3255) (quad 5421 7644 9924 13248)) (n (quad 16653 20139 24659 29281) (quad 34005 39750 45615 51600))) (n (n (quad 58590 65715 72975 81221) (quad 89614 98154 107658 117318)) (n (quad 127134 137889 148806 159885) (quad 171875 184030 196350 209550)))) (n (n (n (quad 222915 236446 250824 265367) (quad 280076 295600 311288 327143)) (n (quad 343780 360581 377549 395267) (quad 413148 431197 449963 468892))) (n (n (quad 487989 507771 527715 547828) (quad 568593 589520 610616 632332)) (n (quad 654209 676256 698890 721685) (quad 744650 768170 791850 815701))))) (n (n (n (n (quad 840074 864607 889311 914505) (quad 939858 965383 991365 1017506)) (n (quad 1043819 1070557 1097453 1124522) (quad 1151983 1179602 1207394 1235546))) (n (n (quad 1263855 1292338 1321148 1350115) (quad 1379256 1408692 1438284 1468051)) (n (quad 1498080 1528265 1558625 1589215) (quad 1619960 1650881 1681999 1713272)))) (n (n (n (quad 1744721 1776335 1808104 1840018) (quad 1872067 1904242 1936534 1968934)) (n (quad 2001434 2034026 2066702 2099455) (quad 2132278 2165164 2198107 2231101))) (n (n (quad 2264140 2297219 2330333 2363477) (quad 2396647 2429839 2463049 2496274)) (n (quad 2529511 2562757 2596010 2629268) (quad 2662529 2695792 2729056 2762320)))))) (quadraticTree 7 2795584 33264 0)) (quadraticTree 8 7053376 33264 0)) (quadraticTree 9 15568960 33264 0))
def tailRank_63_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21944 24528 27331) (quad 30364 33638 37164 40952)) (n (quad 45014 49360 54001 58948) (quad 64212 69803 75733 82012))) (n (n (quad 88651 95661 103053 110837) (quad 119025 127627 136654 146117)) (n (quad 156027 166394 177230 188545) (quad 200350 212656 225474 238814))))) (n (n (n (n (quad 252688 267106 282079 297618) (quad 313734 330437 347739 365650)) (n (quad 384181 403343 423147 443603) (quad 464723 486517 508996 532171))) (n (n (quad 556053 580652 605980 632047) (quad 658864 686442 714792 743924)) (n (quad 773850 804580 836125 868496) (quad 901704 935759 970673 1006456)))) (n (n (n (quad 1043119 1080673 1119128 1158494) (quad 1198781 1239998 1282154 1325258)) (n (quad 1369318 1414342 1460338 1507313) (quad 1555274 1604228 1654181 1705139))) (n (n (quad 1757108 1810093 1864099 1919131) (quad 1975193 2032289 2090423 2149598)) (n (quad 2209817 2271083 2333398 2396764) (quad 2461183 2526656 2593184 2660768)))))) (quadraticTree 7 2729408 69696 1056)) (quadraticTree 8 20233664 204864 1056)) (quadraticTree 9 107146688 475200 1056))
theorem rank_eq_63_33 : buildWUTables 63 33 = (baseRank_63_33, tailRank_63_33) := by
  decide +kernel
private theorem baseStats_63_33 : tailBase 63 33 = (33264, 1462208, 1205776, 69689488) := by decide +kernel
private theorem plateStats_63_33 : tailPlate 63 33 = (1056, 44176) := by decide +kernel
theorem groupStats_229_63_33 : statsWU 229 63 33 = (209616, 27209600, 8583168, 4238650768) :=
  statsWU_of_cached (by decide) baseStats_63_33 plateStats_63_33 (by decide +kernel)
theorem groupStats_230_63_33 : statsWU 230 63 33 = (210672, 27452480, 8627344, 4294513168) :=
  statsWU_of_cached (by decide) baseStats_63_33 plateStats_63_33 (by decide +kernel)
theorem groupStats_231_63_33 : statsWU 231 63 33 = (211728, 27696416, 8671520, 4350862384) :=
  statsWU_of_cached (by decide) baseStats_63_33 plateStats_63_33 (by decide +kernel)
theorem groupStats_232_63_33 : statsWU 232 63 33 = (212784, 27941408, 8715696, 4407700528) :=
  statsWU_of_cached (by decide) baseStats_63_33 plateStats_63_33 (by decide +kernel)
theorem groupStats_235_63_33 : statsWU 235 63 33 = (215952, 28682720, 8848224, 4581169648) :=
  statsWU_of_cached (by decide) baseStats_63_33 plateStats_63_33 (by decide +kernel)
theorem groupStats_236_63_33 : statsWU 236 63 33 = (217008, 28931936, 8892400, 4639984624) :=
  statsWU_of_cached (by decide) baseStats_63_33 plateStats_63_33 (by decide +kernel)
theorem groupStats_237_63_33 : statsWU 237 63 33 = (218064, 29182208, 8936576, 4699299088) :=
  statsWU_of_cached (by decide) baseStats_63_33 plateStats_63_33 (by decide +kernel)
theorem groupStats_238_63_33 : statsWU 238 63 33 = (219120, 29433536, 8980752, 4759115152) :=
  statsWU_of_cached (by decide) baseStats_63_33 plateStats_63_33 (by decide +kernel)
theorem groupStats_243_63_33 : statsWU 243 63 33 = (224400, 30706016, 9201632, 5065793392) :=
  statsWU_of_cached (by decide) baseStats_63_33 plateStats_63_33 (by decide +kernel)
theorem groupStats_244_63_33 : statsWU 244 63 33 = (225456, 30963680, 9245808, 5128663408) :=
  statsWU_of_cached (by decide) baseStats_63_33 plateStats_63_33 (by decide +kernel)
theorem groupStats_245_63_33 : statsWU 245 63 33 = (226512, 31222400, 9289984, 5192049808) :=
  statsWU_of_cached (by decide) baseStats_63_33 plateStats_63_33 (by decide +kernel)
theorem groupStats_246_63_33 : statsWU 246 63 33 = (227568, 31482176, 9334160, 5255954704) :=
  statsWU_of_cached (by decide) baseStats_63_33 plateStats_63_33 (by decide +kernel)

def baseRank_64_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1088 2207 3356) (quad 5589 7881 10230 13656)) (n (quad 17166 20757 25415 30179) (quad 35045 40965 47010 53175))) (n (n (quad 60378 67722 75201 83699) (quad 92351 101150 110946 120906)) (n (quad 131022 142110 153369 164790) (quad 177155 189695 202400 216018)))) (n (n (n (quad 229812 243771 258610 273625) (quad 288805 304832 321035 337403)) (n (quad 354585 371943 389466 407770) (quad 426250 444895 464288 483857))) (n (n (quad 503591 524040 544665 565455) (quad 586927 608575 630388 652850)) (n (quad 675488 698291 721710 745305) (quad 769065 793408 817927 842611))))) (n (n (n (n (quad 867845 893255 918830 944922) (quad 971190 997623 1024540 1051633)) (n (quad 1078891 1106600 1134485 1162535) (quad 1191003 1219647 1248456 1277650))) (n (n (quad 1307020 1336555 1366442 1396505) (quad 1426733 1457280 1488003 1518891)) (n (quad 1550065 1581415 1612930 1644698) (quad 1676642 1708751 1741080 1773585)))) (n (n (n (quad 1806255 1839112 1872145 1905343) (quad 1938696 1972194 2005827 2039586)) (n (quad 2073462 2107446 2141530 2175706) (quad 2209966 2244303 2278710 2313180))) (n (n (quad 2347707 2382285 2416908 2451571) (quad 2486269 2520997 2555751 2590527)) (n (quad 2625321 2660130 2694951 2729781) (quad 2764618 2799460 2834305 2869152)))))) (quadraticTree 7 2904000 34848 0)) (quadraticTree 8 7364544 34848 0)) (quadraticTree 9 16285632 34848 0))
def tailRank_64_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24530 27335) (quad 30371 33649 37180 40975)) (n (quad 45045 49401 54054 59015) (quad 64295 69905 75856 82159))) (n (n (quad 88825 95865 103290 111111) (quad 119339 127985 137060 146575)) (n (quad 156541 166969 177870 189255) (quad 201135 213521 226424 239855))))) (n (n (n (n (quad 253825 268345 283426 299079) (quad 315315 332145 349580 367631)) (n (quad 386309 405625 425590 446215) (quad 467511 489489 512160 535535))) (n (n (quad 559625 584441 609994 636295) (quad 663355 691185 719796 749199)) (n (quad 779405 810425 842270 874951) (quad 908479 942865 978120 1014255)))) (n (n (n (quad 1051281 1089209 1128050 1167815) (quad 1208514 1250157 1292754 1336314)) (n (quad 1380846 1426359 1472861 1520360) (quad 1568864 1618380 1668915 1720476))) (n (n (quad 1773069 1826700 1881375 1937099) (quad 1993877 2051714 2110614 2170581)) (n (quad 2231619 2293731 2356920 2421189) (quad 2486540 2552975 2620496 2689104)))))) (quadraticTree 7 2758800 70785 1089)) (quadraticTree 8 20670672 210177 1089)) (quadraticTree 9 110020944 488961 1089))
theorem rank_eq_64_36 : buildWUTables 64 36 = (baseRank_64_36, tailRank_64_36) := by
  decide +kernel
private theorem baseStats_64_36 : tailBase 64 36 = (34848, 1556544, 1283744, 75376224) := by decide +kernel
private theorem plateStats_64_36 : tailPlate 64 36 = (1089, 46288) := by decide +kernel
theorem groupStats_254_64_36 : statsWU 254 64 36 = (242847, 34628385, 10124752, 5966115903) :=
  statsWU_of_cached (by decide) baseStats_64_36 plateStats_64_36 (by decide +kernel)
theorem groupStats_255_64_36 : statsWU 255 64 36 = (243936, 34906080, 10171040, 6036928128) :=
  statsWU_of_cached (by decide) baseStats_64_36 plateStats_64_36 (by decide +kernel)
theorem groupStats_256_64_36 : statsWU 256 64 36 = (245025, 35184864, 10217328, 6108296832) :=
  statsWU_of_cached (by decide) baseStats_64_36 plateStats_64_36 (by decide +kernel)
theorem groupStats_257_64_36 : statsWU 257 64 36 = (246114, 35464737, 10263616, 6180224193) :=
  statsWU_of_cached (by decide) baseStats_64_36 plateStats_64_36 (by decide +kernel)

def baseRank_81_38 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1715 3467 5260) (quad 8760 12335 15986 21336)) (n (quad 26794 32362 39617 47011) (quad 54546 63753 73127 82670))) (n (n (quad 93867 105256 116839 130055) (quad 143485 157131 172386 187874)) (n (quad 203597 220902 238456 256261) (quad 275618 295237 315120 336522)))) (n (n (n (quad 358196 380144 403575 427285) (quad 451276 476711 502429 528432)) (n (quad 555838 583529 611509 640849) (quad 670477 700395 731632 763156))) (n (n (quad 794974 828065 861446 895120) (quad 930026 965220 1000711 1037388)) (n (quad 1074356 1111620 1150029 1188727) (quad 1227725 1267822 1308211 1348899))))) (n (n (n (n (quad 1390645 1432681 1475020 1518371) (quad 1562015 1605961 1650878 1696086)) (n (quad 1741600 1788039 1834772 1881810) (quad 1929732 1977946 2026469 2075830))) (n (n (quad 2125486 2175450 2226211 2277265) (quad 2328631 2380748 2433161 2485885)) (n (quad 2539319 2593047 2647090 2701797) (quad 2756801 2812119 2868060 2924296)))) (n (n (n (quad 2980850 3037981 3095410 3153156) (quad 3211438 3270016 3328915 3388304)) (n (quad 3447992 3508000 3568457 3629211) (quad 3690289 3751770 3813551 3875655))) (n (n (quad 3938121 4000885 4063976 4127383) (quad 4191091 4255125 4319434 4384043)) (n (quad 4448938 4514107 4579536 4645251) (quad 4711200 4777409 4843865 4910555)))))) (n (n (n (n (n (quad 4977467 5044589 5111909 5179416) (quad 5247099 5314947 5382950 5451098)) (n (quad 5519381 5587790 5656316 5724950) (quad 5793684 5862510 5931420 6000407))) (n (n (quad 6069464 6138584 6207761 6276989) (quad 6346262 6415575 6484923 6554301)) (n (quad 6623705 6693131 6762575 6832034) (quad 6901505 6970985 7040472 7109964)))) (n (n (n (quad 7179459 7248956 7318454 7387952) (quad 7457450 7526948 7596446 7665944)) (n (quad 7735442 7804940 7874438 7943936) (quad 8013434 8082932 8152430 8221928))) (quadraticTree 4 8291426 69498 0))) (quadraticTree 6 9403394 69498 0))) (quadraticTree 8 13851266 69498 0)) (quadraticTree 9 31642754 69498 0))
def tailRank_81_38 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45149 49557 54277 59324) (quad 64710 70450 76556 83044))) (n (n (quad 89925 97216 104928 113077) (quad 121675 130738 140277 150309)) (n (quad 160845 171901 183489 195625) (quad 208320 221591 235449 249910))))) (n (n (n (n (quad 264986 280693 297042 314050) (quad 331728 350092 369154 388930)) (n (quad 409431 430674 452670 475435) (quad 498981 523324 548475 574451))) (n (n (quad 601263 628927 657455 686863) (quad 717162 748369 780495 813556)) (n (quad 847564 882535 918480 955416) (quad 993354 1032310 1072296 1113328)))) (n (n (n (quad 1155417 1198580 1242828 1288177) (quad 1334639 1382230 1430961 1480849)) (n (quad 1531905 1584145 1637581 1692229) (quad 1748100 1805211 1863573 1923202))) (n (n (quad 1984110 2046313 2109822 2174654) (quad 2240820 2308336 2377214 2447469)) (n (quad 2519113 2592161 2666625 2742519) (quad 2819856 2898649 2978911 3060655)))))) (n (n (n (n (n (quad 3143893 3228637 3314899 3402690) (quad 3492021 3582903 3675346 3769360)) (n (quad 3864955 3962140 4060924 4161316) (quad 4263324 4366956 4472220 4579123))) (n (n (quad 4687672 4797874 4909735 5023261) (quad 5138458 5255331 5373885 5494125)) (n (quad 5616055 5739679 5865001 5992024) (quad 6120751 6251185 6383328 6517182)))) (n (n (n (quad 6652749 6790030 6929026 7069738) (quad 7212166 7356310 7502170 7649746)) (n (quad 7799038 7950046 8102770 8257210) (quad 8413366 8571238 8730826 8892130))) (quadraticTree 4 9055150 164736 1716))) (quadraticTree 6 11896846 192192 1716))) (quadraticTree 8 27656590 302016 1716)) (quadraticTree 9 160982926 741312 1716))
theorem rank_eq_81_38 : buildWUTables 81 38 = (baseRank_81_38, tailRank_81_38) := by
  decide +kernel
private theorem baseStats_81_38 : tailBase 81 38 = (69498, 3940222, 3240926, 242013200) := by decide +kernel
private theorem plateStats_81_38 : tailPlate 81 38 = (1716, 92222) := by decide +kernel
theorem groupStats_212_81_38 : statsWU 212 81 38 = (296010, 37124230, 15414230, 5432346920) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_213_81_38 : statsWU 213 81 38 = (297726, 37489738, 15506452, 5510200124) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_237_81_38 : statsWU 237 81 38 = (338910, 46776730, 17719780, 7606390220) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_238_81_38 : statsWU 238 81 38 = (340626, 47185138, 17812002, 7703591324) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_240_81_38 : statsWU 240 81 38 = (344058, 48007102, 17996446, 7900452560) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_241_81_38 : statsWU 241 81 38 = (345774, 48420658, 18088668, 8000119556) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_243_81_38 : statsWU 243 81 38 = (349206, 49252918, 18273112, 8201943464) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_244_81_38 : statsWU 244 81 38 = (350922, 49671622, 18365334, 8304107240) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_248_81_38 : statsWU 248 81 38 = (357786, 51363598, 18734222, 8721187904) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_262_81_38 : statsWU 262 81 38 = (381810, 57501730, 20025330, 10289871020) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_263_81_38 : statsWU 263 81 38 = (383526, 57953038, 20117552, 10408565024) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_264_81_38 : statsWU 264 81 38 = (385242, 58406062, 20209774, 10528163360) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_265_81_38 : statsWU 265 81 38 = (386958, 58860802, 20301996, 10648669460) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_266_81_38 : statsWU 266 81 38 = (388674, 59317258, 20394218, 10770086756) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_267_81_38 : statsWU 267 81 38 = (390390, 59775430, 20486440, 10892418680) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_268_81_38 : statsWU 268 81 38 = (392106, 60235318, 20578662, 11015668664) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_269_81_38 : statsWU 269 81 38 = (393822, 60696922, 20670884, 11139840140) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_270_81_38 : statsWU 270 81 38 = (395538, 61160242, 20763106, 11264936540) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_271_81_38 : statsWU 271 81 38 = (397254, 61625278, 20855328, 11390961296) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_272_81_38 : statsWU 272 81 38 = (398970, 62092030, 20947550, 11517917840) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_274_81_38 : statsWU 274 81 38 = (402402, 63030682, 21131994, 11774640020) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_277_81_38 : statsWU 277 81 38 = (407550, 64451530, 21408660, 12166797500) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_278_81_38 : statsWU 278 81 38 = (409266, 64928578, 21500882, 12299416844) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_279_81_38 : statsWU 279 81 38 = (410982, 65407342, 21593104, 12432992000) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_280_81_38 : statsWU 280 81 38 = (412698, 65887822, 21685326, 12567526400) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_288_81_38 : statsWU 288 81 38 = (426426, 69793438, 22423102, 13678746224) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_289_81_38 : statsWU 289 81 38 = (428142, 70289362, 22515324, 13822068260) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_290_81_38 : statsWU 290 81 38 = (429858, 70787002, 22607546, 13966383860) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_291_81_38 : statsWU 291 81 38 = (431574, 71286358, 22699768, 14111696456) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_292_81_38 : statsWU 292 81 38 = (433290, 71787430, 22791990, 14258009480) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_293_81_38 : statsWU 293 81 38 = (435006, 72290218, 22884212, 14405326364) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_299_81_38 : statsWU 299 81 38 = (445302, 75342982, 23437544, 15310500920) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)

def baseRank_82_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1763 3566 5408) (quad 9009 12687 16440 21945)) (n (quad 27561 33285 40751 48359) (quad 56105 65580 75225 85035))) (n (n (quad 96558 108276 120183 133784) (quad 147602 161630 177330 193266)) (n (quad 209430 227241 245304 263610) (quad 283535 303725 324170 346203)))) (n (n (n (quad 368511 391083 415209 439617) (quad 464295 490490 516971 543725)) (n (quad 571956 600474 629265 659491) (quad 690004 720790 752969 785435))) (n (n (quad 818174 852264 886641 921291) (quad 957250 993496 1030015 1067801)) (n (quad 1105874 1144220 1183791 1223649) (quad 1263780 1305094 1346695 1388569))))) (n (n (n (n (quad 1431584 1474886 1518461 1563135) (quad 1608096 1653330 1699621 1746199)) (n (quad 1793050 1840916 1889069 1937495) (quad 1986894 2036580 2086539 2137429))) (n (n (quad 2188606 2240056 2292395 2345021) (quad 2397920 2451666 2505699 2560005)) (n (quad 2615116 2670514 2726185 2782619) (quad 2839340 2896334 2954049 3012051)))) (n (n (n (quad 3070326 3129280 3188521 3248035) (quad 3308186 3368624 3429335 3490641)) (n (quad 3552234 3614100 3676519 3739225) (quad 3802204 3865694 3929471 3993521))) (n (n (quad 4058040 4122846 4187925 4253431) (quad 4319224 4385290 4451741 4518479)) (n (quad 4585490 4652844 4720485 4788399) (quad 4856614 4925116 4993891 5062926)))))) (n (n (n (n (n (quad 5132208 5201724 5271462 5341410) (quad 5411556 5481889 5552398 5623072)) (n (quad 5693901 5764875 5835984 5907219) (quad 5978571 6050031 6121591 6193243))) (n (n (quad 6264979 6336792 6408675 6480621) (quad 6552624 6624678 6696777 6768916)) (n (quad 6841090 6913294 6985524 7057776) (quad 7130046 7202331 7274628 7346934)))) (n (n (n (quad 7419247 7491565 7563886 7636209) (quad 7708533 7780857 7853181 7925505)) (n (quad 7997829 8070153 8142477 8214801) (quad 8287125 8359449 8431773 8504097))) (quadraticTree 4 8576421 72324 0))) (quadraticTree 6 9733605 72324 0))) (quadraticTree 8 14362341 72324 0)) (quadraticTree 9 32877285 72324 0))
def tailRank_82_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64736 70490 76615 83125))) (n (n (quad 90034 97356 105105 113295) (quad 121940 131054 140651 150745)) (n (quad 161350 172480 184149 196371) (quad 209160 222530 236495 251069))))) (n (n (n (n (quad 266266 282100 298585 315735) (quad 333564 352086 371315 391265)) (n (quad 411950 433384 455581 478555) (quad 502320 526890 552279 578501))) (n (n (quad 605570 633500 662305 691999) (quad 722596 754110 786555 819945)) (n (quad 854294 889616 925925 963235) (quad 1001560 1040914 1081311 1122765)))) (n (n (n (quad 1165290 1208900 1253609 1299431) (quad 1346380 1394470 1443715 1494129)) (n (quad 1545726 1598520 1652525 1707755) (quad 1764224 1821946 1880935 1941205))) (n (n (quad 2002770 2065644 2129841 2195375) (quad 2262260 2330510 2400139 2471161)) (n (quad 2543590 2617440 2692725 2769459) (quad 2847656 2927330 3008495 3091164)))))) (n (n (n (n (n (quad 3175350 3261066 3348324 3437136) (quad 3527514 3619469 3713012 3808154)) (n (quad 3904905 4003275 4103274 4204911) (quad 4308195 4413135 4519739 4628015))) (n (n (quad 4737971 4849614 4962951 5077989) (quad 5194734 5313192 5433369 5555270)) (n (quad 5678900 5804264 5931366 6060210) (quad 6190800 6323139 6457230 6593076)))) (n (n (n (quad 6730679 6870041 7011164 7154049) (quad 7298697 7445109 7593285 7743225)) (n (quad 7894929 8048397 8203629 8360625) (quad 8519385 8679909 8842197 9006249))) (quadraticTree 4 9172065 167580 1764))) (quadraticTree 6 12065025 195804 1764))) (quadraticTree 8 28152705 308700 1764)) (quadraticTree 9 164756865 760284 1764))
theorem rank_eq_82_41 : buildWUTables 82 41 = (baseRank_82_41, tailRank_82_41) := by
  decide +kernel
private theorem baseStats_82_41 : tailBase 82 41 = (72324, 4152603, 3423623, 258250923) := by decide +kernel
private theorem plateStats_82_41 : tailPlate 82 41 = (1764, 96145) := by decide +kernel
theorem groupStats_233_82_41 : statsWU 233 82 41 = (340452, 46382763, 18037663, 7425714555) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_234_82_41 : statsWU 234 82 41 = (342216, 46795539, 18133808, 7522304139) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_235_82_41 : statsWU 235 82 41 = (343980, 47210079, 18229953, 7619721039) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_236_82_41 : statsWU 236 82 41 = (345744, 47626383, 18326098, 7717968783) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_237_82_41 : statsWU 237 82 41 = (347508, 48044451, 18422243, 7817050899) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_241_82_41 : statsWU 241 82 41 = (354564, 49734363, 18806823, 8221793643) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_246_82_41 : statsWU 246 82 41 = (363384, 51886443, 19287548, 8746918803) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_251_82_41 : statsWU 251 82 41 = (372204, 54082623, 19768273, 9293785263) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_256_82_41 : statsWU 256 82 41 = (381024, 56322903, 20248998, 9862834023) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_257_82_41 : statsWU 257 82 41 = (382788, 56776251, 20345143, 9979344459) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_258_82_41 : statsWU 258 82 41 = (384552, 57231363, 20441288, 10096763355) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_259_82_41 : statsWU 259 82 41 = (386316, 57688239, 20537433, 10215094239) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_260_82_41 : statsWU 260 82 41 = (388080, 58146879, 20633578, 10334340639) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_261_82_41 : statsWU 261 82 41 = (389844, 58607283, 20729723, 10454506083) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_262_82_41 : statsWU 262 82 41 = (391608, 59069451, 20825868, 10575594099) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_263_82_41 : statsWU 263 82 41 = (393372, 59533383, 20922013, 10697608215) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_264_82_41 : statsWU 264 82 41 = (395136, 59999079, 21018158, 10820551959) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_265_82_41 : statsWU 265 82 41 = (396900, 60466539, 21114303, 10944428859) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_266_82_41 : statsWU 266 82 41 = (398664, 60935763, 21210448, 11069242443) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_268_82_41 : statsWU 268 82 41 = (402192, 61879503, 21402738, 11321693775) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_269_82_41 : statsWU 269 82 41 = (403956, 62354019, 21498883, 11449338579) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_270_82_41 : statsWU 270 82 41 = (405720, 62830299, 21595028, 11577934179) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_271_82_41 : statsWU 271 82 41 = (407484, 63308343, 21691173, 11707484103) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_272_82_41 : statsWU 272 82 41 = (409248, 63788151, 21787318, 11837991879) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_273_82_41 : statsWU 273 82 41 = (411012, 64269723, 21883463, 11969461035) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_274_82_41 : statsWU 274 82 41 = (412776, 64753059, 21979608, 12101895099) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_275_82_41 : statsWU 275 82 41 = (414540, 65238159, 22075753, 12235297599) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_276_82_41 : statsWU 276 82 41 = (416304, 65725023, 22171898, 12369672063) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_277_82_41 : statsWU 277 82 41 = (418068, 66213651, 22268043, 12505022019) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_278_82_41 : statsWU 278 82 41 = (419832, 66704043, 22364188, 12641350995) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_279_82_41 : statsWU 279 82 41 = (421596, 67196199, 22460333, 12778662519) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_280_82_41 : statsWU 280 82 41 = (423360, 67690119, 22556478, 12916960119) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_282_82_41 : statsWU 282 82 41 = (426888, 68683251, 22748768, 13196527659) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_283_82_41 : statsWU 283 82 41 = (428652, 69182463, 22844913, 13337804655) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_284_82_41 : statsWU 284 82 41 = (430416, 69683439, 22941058, 13480081839) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_285_82_41 : statsWU 285 82 41 = (432180, 70186179, 23037203, 13623362739) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_286_82_41 : statsWU 286 82 41 = (433944, 70690683, 23133348, 13767650883) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_287_82_41 : statsWU 287 82 41 = (435708, 71196951, 23229493, 13912949799) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_288_82_41 : statsWU 288 82 41 = (437472, 71704983, 23325638, 14059263015) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_289_82_41 : statsWU 289 82 41 = (439236, 72214779, 23421783, 14206594059) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_290_82_41 : statsWU 290 82 41 = (441000, 72726339, 23517928, 14354946459) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_291_82_41 : statsWU 291 82 41 = (442764, 73239663, 23614073, 14504323743) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)

def baseRank_102_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2703 5456 8258) (quad 13759 19357 25050 33435)) (n (quad 41961 50625 61971 73499) (quad 85205 99580 114175 128985))) (n (n (quad 146448 164166 182133 202734) (quad 223622 244790 268570 292666)) (n (quad 317070 344061 371394 399060) (quad 429285 459875 490820 524293)))) (n (n (n (quad 558151 592383 629109 666237) (quad 703755 743730 784121 824915)) (n (quad 868126 911764 955815 1002240) (quad 1049100 1096380 1145988 1196036))) (n (n (quad 1246508 1299259 1352452 1406070) (quad 1461915 1518202 1574914 1633801)) (n (quad 1693130 1752884 1814761 1877080) (quad 1939824 2004639 2069896 2135578))))) (n (n (n (n (quad 2203279 2271422 2339990 2410525) (quad 2481502 2552904 2626221 2699980)) (n (quad 2774164 2850211 2926700 3003614) (quad 3082339 3161506 3241098 3322449))) (n (n (quad 3404242 3486460 3570385 3654752) (quad 3739544 3825991 3912880 4000194)) (n (quad 4089111 4178470 4268254 4359589) (quad 4451366 4543568 4637269 4731412)))) (n (n (n (quad 4825980 4921995 5018452 5115334) (quad 5213611 5312330 5411474 5511961)) (n (quad 5612890 5714244 5816889 5919976) (quad 6023488 6128239 6233432 6339050))) (n (n (quad 6445855 6553102 6660774 6769581) (quad 6878830 6988504 7099261 7210460)) (n (quad 7322084 7434739 7547836 7661358) (quad 7775859 7890802 8006170 8122465)))))) (n (n (n (n (n (quad 8239202 8356364 8474401 8592880) (quad 8711784 8831511 8951680 9072274)) (n (quad 9193639 9315446 9437678 9560629) (quad 9684022 9807840 9932325 10057252))) (n (n (quad 10182604 10308571 10434980 10561814) (quad 10689211 10817050 10945314 11074089)) (n (quad 11203306 11332948 11463049 11593592) (quad 11724560 11855936 11987704 12119848)))) (n (n (n (quad 12252352 12385201 12518380 12651874) (quad 12785669 12919751 13054106 13188721)) (n (quad 13323583 13458679 13593997 13729525) (quad 13865251 14001164 14137253 14273507))) (n (n (quad 14409916 14546470 14683159 14819974) (quad 14956906 15093946 15231086 15368318)) (n (quad 15505634 15643027 15780490 15918016) (quad 16055599 16193233 16330912 16468631))))) (n (n (n (n (quad 16606385 16744169 16881979 17019811) (quad 17157661 17295526 17433403 17571289)) (n (quad 17709182 17847080 17984981 18122884) (quad 18260788 18398692 18536596 18674500))) (quadraticTree 4 18812404 137904 0)) (quadraticTree 5 21018868 137904 0)))) (quadraticTree 8 25431796 137904 0)) (quadraticTree 9 60735220 137904 0))
def tailRank_102_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131498 141242 151515)) (n (quad 162334 173716 185679 198240) (quad 211416 225225 239684 254810))))) (n (n (n (n (quad 270621 287134 304366 322335) (quad 341058 360552 380835 401924)) (n (quad 423836 446589 470200 494686) (quad 520065 546354 573570 601731))) (n (n (quad 630854 660956 692055 724168) (quad 757312 791505 826764 863106)) (n (quad 900549 939110 978806 1019655) (quad 1061674 1104880 1149291 1194924)))) (n (n (n (quad 1241796 1289925 1339328 1390022) (quad 1442025 1495354 1550026 1606059)) (n (quad 1663470 1722276 1782495 1844144) (quad 1907240 1971801 2037844 2105386))) (n (n (quad 2174445 2245038 2317182 2390895) (quad 2466194 2543096 2621619 2701780)) (n (quad 2783596 2867085 2952264 3039150) (quad 3127761 3218114 3310226 3404115)))))) (n (n (n (n (n (quad 3499798 3597292 3696615 3797784) (quad 3900816 4005729 4112540 4221266)) (n (quad 4331925 4444534 4559110 4675671) (quad 4794234 4914816 5037435 5162108))) (n (n (quad 5288852 5417685 5548624 5681686) (quad 5816889 5954250 6093786 6235515)) (n (quad 6379454 6525620 6674031 6824704) (quad 6977656 7132904 7290464 7450352)))) (n (n (n (quad 7612584 7777175 7944140 8113494) (quad 8285251 8459425 8636030 8815079)) (n (quad 8996585 9180561 9367019 9555971) (quad 9747429 9941404 10137907 10336949))) (n (n (quad 10538540 10742690 10949409 11158706) (quad 11370590 11585070 11802154 12021850)) (n (quad 12244166 12469109 12696686 12926904) (quad 13159769 13395287 13633464 13874305))))) (n (n (n (n (quad 14117815 14363999 14612861 14864405) (quad 15118635 15375554 15635165 15897471)) (n (quad 16162474 16430176 16700579 16973684) (quad 17249492 17528004 17809220 18093140))) (quadraticTree 4 18379764 289328 2704)) (quadraticTree 5 23333492 332592 2704)))) (quadraticTree 8 35317620 419120 2704)) (quadraticTree 9 230870900 1111344 2704))
theorem rank_eq_102_52 : buildWUTables 102 52 = (baseRank_102_52, tailRank_102_52) := by
  decide +kernel
private theorem baseStats_102_52 : tailBase 102 52 = (137904, 9871628, 8136778, 764896028) := by decide +kernel
private theorem plateStats_102_52 : tailPlate 102 52 = (2704, 183430) := by decide +kernel
theorem groupStats_295_102_52 : statsWU 295 102 52 = (662480, 113999964, 43722198, 23079572204) :=
  statsWU_of_cached (by decide) baseStats_102_52 plateStats_102_52 (by decide +kernel)
theorem groupStats_303_102_52 : statsWU 303 102 52 = (684112, 120478748, 45189638, 25020081580) :=
  statsWU_of_cached (by decide) baseStats_102_52 plateStats_102_52 (by decide +kernel)
theorem groupStats_304_102_52 : statsWU 304 102 52 = (686816, 121300764, 45373068, 25269974444) :=
  statsWU_of_cached (by decide) baseStats_102_52 plateStats_102_52 (by decide +kernel)

end Koala7000.Anchor25QCert
