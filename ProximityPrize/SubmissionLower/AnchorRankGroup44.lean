import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_43_19 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 499 1016 1555) (quad 2585 3652 4757 6345)) (n (quad 7984 9676 11839 14065) (quad 16356 19103 21922 24815))) (n (n (quad 28146 31555 35044 38950) (quad 42937 47008 51473 56022)) (n (quad 60657 65664 70755 75936) (quad 81463 87077 92780 98807)))) (n (n (n (quad 104919 111124 117626 124216) (quad 130898 137855 144898 152037)) (n (quad 159424 166900 174471 182268) (quad 190152 198135 206317 214589))) (n (n (quad 222959 231506 240141 248878) (quad 257765 266743 275822 285029)) (n (quad 294325 303726 313228 322822) (quad 332520 342297 352165 362116))))) (n (n (n (n (quad 372145 382244 392426 402665) (quad 412974 423346 433775 444255)) (n (quad 454780 465345 475945 486575) (quad 497231 507909 518605 529316))) (n (n (quad 540039 550771 561510 572254) (quad 583001 593750 604500 615250)) (n (quad 626000 636750 647500 658250) (quad 669000 679750 690500 701250)))) (quadraticTree 5 712000 10750 0))) (quadraticTree 7 1056000 10750 0)) (quadraticTree 8 2432000 10750 0)) (quadraticTree 9 5184000 10750 0))
def tailRank_43_19 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4185 4947 5806)) (n (quad 6770 7845 9040 10360) (quad 11815 13410 15155 17055)))) (n (n (n (quad 19120 21355 23770 26370) (quad 29165 32160 35365 38785)) (n (quad 42430 46305 50420 54780) (quad 59395 64270 69415 74835))) (n (n (quad 80540 86535 92830 99430) (quad 106345 113580 121145 129045)) (n (quad 137290 145885 154840 164160) (quad 173855 183930 194394 205253))))) (n (n (n (n (quad 216515 228186 240274 252785) (quad 265726 279104 292925 307195)) (n (quad 321920 337105 352755 368875) (quad 385469 402541 420095 438134))) (n (n (quad 456661 475679 495190 515196) (quad 535699 556700 578200 600200)) (n (quad 622700 645700 669200 693200) (quad 717700 742700 768200 794200)))) (quadraticTree 5 820700 27000 500))) (quadraticTree 7 1932700 43000 500)) (quadraticTree 8 11500700 107000 500)) (quadraticTree 9 55212700 235000 500))
theorem rank_eq_43_19 : buildWUTables 43 19 = (baseRank_43_19, tailRank_43_19) := by
  decide +kernel
private theorem baseStats_43_19 : tailBase 43 19 = (10750, 320000, 262030, 10354750) := by decide +kernel
private theorem plateStats_43_19 : tailPlate 43 19 = (500, 14170) := by decide +kernel
theorem groupStats_173_43_19 : statsWU 173 43 19 = (76250, 7394000, 2118300, 868011750) :=
  statsWU_of_cached (by decide) baseStats_43_19 plateStats_43_19 (by decide +kernel)
theorem groupStats_174_43_19 : statsWU 174 43 19 = (76750, 7481000, 2132470, 883149750) :=
  statsWU_of_cached (by decide) baseStats_43_19 plateStats_43_19 (by decide +kernel)
theorem groupStats_175_43_19 : statsWU 175 43 19 = (77250, 7568500, 2146640, 898462250) :=
  statsWU_of_cached (by decide) baseStats_43_19 plateStats_43_19 (by decide +kernel)
theorem groupStats_177_43_19 : statsWU 177 43 19 = (78250, 7745000, 2174980, 929614750) :=
  statsWU_of_cached (by decide) baseStats_43_19 plateStats_43_19 (by decide +kernel)
theorem groupStats_178_43_19 : statsWU 178 43 19 = (78750, 7834000, 2189150, 945456750) :=
  statsWU_of_cached (by decide) baseStats_43_19 plateStats_43_19 (by decide +kernel)
theorem groupStats_179_43_19 : statsWU 179 43 19 = (79250, 7923500, 2203320, 961477250) :=
  statsWU_of_cached (by decide) baseStats_43_19 plateStats_43_19 (by decide +kernel)
theorem groupStats_180_43_19 : statsWU 180 43 19 = (79750, 8013500, 2217490, 977677250) :=
  statsWU_of_cached (by decide) baseStats_43_19 plateStats_43_19 (by decide +kernel)
theorem groupStats_181_43_19 : statsWU 181 43 19 = (80250, 8104000, 2231660, 994057750) :=
  statsWU_of_cached (by decide) baseStats_43_19 plateStats_43_19 (by decide +kernel)

def baseRank_63_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1053 2135 3248) (quad 5408 7625 9900 13214)) (n (quad 16610 20088 24594 29204) (quad 33917 39644 45494 51465))) (n (n (quad 58433 65540 72783 81003) (quad 89375 97895 107369 117005)) (n (quad 126798 137519 148409 159462) (quad 171414 183539 195830 208988)))) (n (n (n (quad 222321 235821 250156 264666) (quad 279345 294824 310480 326304)) (n (quad 342896 359664 376602 394273) (quad 412122 430140 448859 467755))) (n (n (quad 486822 506555 526467 546549) (quad 567265 588159 609225 630890)) (n (quad 652735 674751 697334 720096) (quad 743031 766498 790146 813966))))) (n (n (n (n (quad 838286 862786 887460 912599) (quad 937920 963414 989341 1015449)) (n (quad 1041732 1068413 1095277 1122315) (quad 1149719 1177305 1205067 1233160))) (n (n (quad 1261437 1289889 1318640 1347574) (quad 1376685 1406060 1435620 1465356)) (n (quad 1495324 1525476 1555806 1586333) (quad 1617046 1647936 1678991 1710232)))) (n (n (n (quad 1741618 1773169 1804875 1836726) (quad 1868712 1900824 1933053 1965390)) (n (quad 1997827 2030356 2062969 2095659) (quad 2128419 2161242 2194122 2227053))) (n (n (quad 2260029 2293045 2326096 2359177) (quad 2392284 2425413 2458560 2491722)) (n (quad 2524896 2558079 2591269 2624464) (quad 2657662 2690862 2724063 2757264)))))) (quadraticTree 7 2790465 33201 0)) (quadraticTree 8 7040193 33201 0)) (quadraticTree 9 15539649 33201 0))
def tailRank_63_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19568 21942 24523 27323) (quad 30351 33620 37139 40920)) (n (quad 44973 49310 53940 58876) (quad 64127 69705 75620 81884))) (n (n (quad 88506 95499 102872 110637) (quad 118804 127385 136389 145829)) (n (quad 155714 166056 176865 188153) (quad 199929 212206 224993 238302))))) (n (n (n (n (quad 252143 266528 281466 296970) (quad 313049 329715 346978 364850)) (n (quad 383340 402461 422222 442635) (quad 463710 485459 507891 531019))) (n (n (quad 554852 579402 604679 630695) (quad 657459 684984 713279 742356)) (n (quad 772225 802898 834384 866696) (quad 899843 933837 968688 1004407)))) (n (n (n (quad 1041004 1078490 1116875 1156169) (quad 1196382 1237523 1279601 1322625)) (n (quad 1366603 1411543 1457453 1504340) (quad 1552211 1601073 1650932 1701794))) (n (n (quad 1753665 1806550 1860454 1915382) (quad 1971338 2028326 2086350 2145413)) (n (quad 2205518 2266668 2328865 2392111) (quad 2456408 2521757 2588159 2655615)))))) (quadraticTree 7 2724125 69564 1054)) (quadraticTree 8 20195229 204476 1054)) (quadraticTree 9 106943645 474300 1054))
theorem rank_eq_63_30 : buildWUTables 63 30 = (baseRank_63_30, tailRank_63_30) := by
  decide +kernel
private theorem baseStats_63_30 : tailBase 63 30 = (33201, 1459263, 1201839, 69546609) := by decide +kernel
private theorem plateStats_63_30 : tailPlate 63 30 = (1054, 44051) := by decide +kernel
theorem groupStats_141_63_30 : statsWU 141 63 30 = (116467, 9952395, 4681868, 979144393) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_142_63_30 : statsWU 142 63 30 = (117521, 10102063, 4725919, 1000397249) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_143_63_30 : statsWU 143 63 30 = (118575, 10252785, 4769970, 1021950495) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_144_63_30 : statsWU 144 63 30 = (119629, 10404561, 4814021, 1043806239) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_145_63_30 : statsWU 145 63 30 = (120683, 10557391, 4858072, 1065966589) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_146_63_30 : statsWU 146 63 30 = (121737, 10711275, 4902123, 1088433653) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_147_63_30 : statsWU 147 63 30 = (122791, 10866213, 4946174, 1111209539) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_165_63_30 : statsWU 165 63 30 = (141763, 13835331, 5739092, 1576387169) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_168_63_30 : statsWU 168 63 30 = (144925, 14363385, 5871245, 1664574295) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_169_63_30 : statsWU 169 63 30 = (145979, 14541511, 5915296, 1694677589) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_170_63_30 : statsWU 170 63 30 = (147033, 14720691, 5959347, 1725138189) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_171_63_30 : statsWU 171 63 30 = (148087, 14900925, 6003398, 1755958203) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_172_63_30 : statsWU 172 63 30 = (149141, 15082213, 6047449, 1787139739) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_173_63_30 : statsWU 173 63 30 = (150195, 15264555, 6091500, 1818684905) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_174_63_30 : statsWU 174 63 30 = (151249, 15447951, 6135551, 1850595809) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_177_63_30 : statsWU 177 63 30 = (154411, 16004463, 6267704, 1948544029) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_209_63_30 : statsWU 209 63 30 = (188139, 22530831, 7677336, 3214271549) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_211_63_30 : statsWU 211 63 30 = (190247, 22974565, 7765438, 3307678083) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_230_63_30 : statsWU 230 63 30 = (210273, 27400311, 8602407, 4286368729) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_231_63_30 : statsWU 231 63 30 = (211327, 27643785, 8646458, 4342611223) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_232_63_30 : statsWU 232 63 30 = (212381, 27888313, 8690509, 4399341719) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)
theorem groupStats_233_63_30 : statsWU 233 63 30 = (213435, 28133895, 8734560, 4456562325) :=
  statsWU_of_cached (by decide) baseStats_63_30 plateStats_63_30 (by decide +kernel)

def baseRank_64_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1088 2207 3356) (quad 5589 7881 10230 13656)) (n (quad 17166 20757 25415 30179) (quad 35045 40965 47010 53175))) (n (n (quad 60378 67722 75201 83699) (quad 92351 101150 110946 120906)) (n (quad 131022 142110 153369 164790) (quad 177155 189695 202400 216018)))) (n (n (n (quad 229812 243771 258610 273625) (quad 288805 304832 321035 337403)) (n (quad 354585 371943 389466 407770) (quad 426250 444895 464288 483857))) (n (n (quad 503591 524040 544665 565455) (quad 586927 608575 630388 652850)) (n (quad 675488 698291 721710 745305) (quad 769065 793408 817927 842611))))) (n (n (n (n (quad 867845 893255 918830 944922) (quad 971190 997623 1024540 1051633)) (n (quad 1078891 1106600 1134485 1162535) (quad 1191003 1219647 1248456 1277650))) (n (n (quad 1307020 1336555 1366442 1396505) (quad 1426733 1457280 1488003 1518891)) (n (quad 1550065 1581415 1612930 1644698) (quad 1676642 1708751 1741080 1773585)))) (n (n (n (quad 1806255 1839112 1872145 1905343) (quad 1938696 1972194 2005827 2039586)) (n (quad 2073462 2107446 2141530 2175706) (quad 2209966 2244303 2278710 2313180))) (n (n (quad 2347707 2382285 2416908 2451571) (quad 2486269 2520997 2555751 2590527)) (n (quad 2625321 2660130 2694951 2729781) (quad 2764618 2799460 2834305 2869152)))))) (quadraticTree 7 2904000 34848 0)) (quadraticTree 8 7364544 34848 0)) (quadraticTree 9 16285632 34848 0))
def tailRank_64_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24530 27335) (quad 30371 33649 37180 40975)) (n (quad 45045 49401 54054 59015) (quad 64295 69905 75856 82159))) (n (n (quad 88825 95865 103290 111111) (quad 119339 127985 137060 146575)) (n (quad 156541 166969 177870 189255) (quad 201135 213521 226424 239855))))) (n (n (n (n (quad 253825 268345 283426 299079) (quad 315315 332145 349580 367631)) (n (quad 386309 405625 425590 446215) (quad 467511 489489 512160 535535))) (n (n (quad 559625 584441 609994 636295) (quad 663355 691185 719796 749199)) (n (quad 779405 810425 842270 874951) (quad 908479 942865 978120 1014255)))) (n (n (n (quad 1051281 1089209 1128050 1167815) (quad 1208514 1250157 1292754 1336314)) (n (quad 1380846 1426359 1472861 1520360) (quad 1568864 1618380 1668915 1720476))) (n (n (quad 1773069 1826700 1881375 1937099) (quad 1993877 2051714 2110614 2170581)) (n (quad 2231619 2293731 2356920 2421189) (quad 2486540 2552975 2620496 2689104)))))) (quadraticTree 7 2758800 70785 1089)) (quadraticTree 8 20670672 210177 1089)) (quadraticTree 9 110020944 488961 1089))
theorem rank_eq_64_33 : buildWUTables 64 33 = (baseRank_64_33, tailRank_64_33) := by
  decide +kernel
private theorem baseStats_64_33 : tailBase 64 33 = (34848, 1556544, 1283744, 75376224) := by decide +kernel
private theorem plateStats_64_33 : tailPlate 64 33 = (1089, 46288) := by decide +kernel
theorem groupStats_227_64_33 : statsWU 227 64 33 = (213444, 27542262, 8874976, 4256576478) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)
theorem groupStats_228_64_33 : statsWU 228 64 33 = (214533, 27790554, 8921264, 4313187054) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)
theorem groupStats_229_64_33 : statsWU 229 64 33 = (215622, 28039935, 8967552, 4370295303) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)
theorem groupStats_230_64_33 : statsWU 230 64 33 = (216711, 28290405, 9013840, 4427903403) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)
theorem groupStats_231_64_33 : statsWU 231 64 33 = (217800, 28541964, 9060128, 4486013532) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)
theorem groupStats_234_64_33 : statsWU 234 64 33 = (221067, 29303175, 9198992, 4663377873) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)
theorem groupStats_235_64_33 : statsWU 235 64 33 = (222156, 29559090, 9245280, 4723517898) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)
theorem groupStats_236_64_33 : statsWU 236 64 33 = (223245, 29816094, 9291568, 4784170842) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)
theorem groupStats_242_64_33 : statsWU 242 64 33 = (229779, 31380987, 9569296, 5158981773) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)
theorem groupStats_243_64_33 : statsWU 243 64 33 = (230868, 31645614, 9615584, 5223286134) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)
theorem groupStats_248_64_33 : statsWU 248 64 33 = (236313, 32985084, 9847024, 5552806644) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)
theorem groupStats_249_64_33 : statsWU 249 64 33 = (237402, 33256245, 9893312, 5620325733) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)
theorem groupStats_250_64_33 : statsWU 250 64 33 = (238491, 33528495, 9939600, 5688388233) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)
theorem groupStats_251_64_33 : statsWU 251 64 33 = (239580, 33801834, 9985888, 5756996322) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)
theorem groupStats_255_64_33 : statsWU 255 64 33 = (243936, 34906080, 10171040, 6036928128) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)
theorem groupStats_256_64_33 : statsWU 256 64 33 = (245025, 35184864, 10217328, 6108296832) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)
theorem groupStats_257_64_33 : statsWU 257 64 33 = (246114, 35464737, 10263616, 6180224193) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)
theorem groupStats_258_64_33 : statsWU 258 64 33 = (247203, 35745699, 10309904, 6252712389) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)

def baseRank_65_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1121 2273 3456) (quad 5756 8115 10533 14061)) (n (quad 17673 21369 26165 31067) (quad 36075 42170 48390 54735))) (n (n (quad 62151 69708 77406 86156) (quad 95060 104118 114206 124458)) (n (quad 134874 146295 157887 169650) (quad 182390 195305 208395 222431)))) (n (n (n (quad 236643 251031 266332 281808) (quad 297461 313993 330700 347584)) (n (quad 365314 383218 401300 420194) (quad 439262 458508 478533 498731))) (n (n (quad 519108 540230 561525 582999) (quad 605185 627543 650081 673297)) (n (quad 696685 720253 744466 768850) (quad 793415 818591 843938 869466))))) (n (n (n (n (quad 895572 921848 948306 975308) (quad 1002480 1029834 1057699 1085733)) (n (quad 1113950 1142644 1171507 1200553) (quad 1230043 1259701 1289543 1319795))) (n (n (quad 1350215 1380819 1411800 1442948) (quad 1474281 1505957 1537800 1569828)) (n (quad 1602166 1634670 1667360 1700326) (quad 1733458 1766776 1800337 1834063)))) (n (n (n (quad 1867976 1902098 1936385 1970859) (quad 2005509 2040324 2075294 2110409)) (n (quad 2145659 2181035 2216528 2252129) (quad 2287830 2323623 2359500 2395454))) (n (n (quad 2431478 2467565 2503709 2539904) (quad 2576144 2612424 2648739 2685084)) (n (quad 2721455 2757848 2794259 2830685) (quad 2867123 2903570 2940024 2976483)))))) (n (n (n (n (n (quad 3012945 3049409 3085874 3122339) (quad 3158804 3195269 3231734 3268199)) (n (quad 3304664 3341129 3377594 3414059) (quad 3450524 3486989 3523454 3559919))) (quadraticTree 4 3596384 36465 0)) (quadraticTree 5 4179824 36465 0)) (quadraticTree 6 5346704 36465 0))) (quadraticTree 8 7680464 36465 0)) (quadraticTree 9 17015504 36465 0))
def tailRank_65_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24530 27336) (quad 30373 33653 37187 40986)) (n (quad 45061 49424 54085 59056) (quad 64348 69972 75939 82261))) (n (n (quad 88948 96012 103464 111315) (quad 119576 128259 137374 146933)) (n (quad 156947 167427 178384 189830) (quad 201775 214231 227209 240720))))) (n (n (n (n (quad 254775 269386 284563 300318) (quad 316662 333606 351161 369339)) (n (quad 388150 407606 427718 448497) (quad 469954 492101 514948 538507))) (n (n (quad 562789 587805 613566 640084) (quad 667369 695433 724287 753942)) (n (quad 784409 815700 847825 880796) (quad 914624 949320 984895 1021361)))) (n (n (n (quad 1058728 1097008 1136212 1176351) (quad 1217436 1259478 1302487 1346473)) (n (quad 1391446 1437415 1484389 1532377) (quad 1581387 1631427 1682505 1734628))) (n (n (quad 1787803 1842037 1897336 1953706) (quad 2011153 2069682 2129298 2190006)) (n (quad 2251810 2314714 2378722 2443837) (quad 2510062 2577400 2645853 2715423)))))) (n (n (n (n (n (quad 2786112 2857921 2930851 3004903) (quad 3080077 3156373 3233791 3312331)) (n (quad 3391993 3472777 3554683 3637711) (quad 3721861 3807133 3893527 3981043))) (quadraticTree 4 4069681 89760 1122)) (quadraticTree 5 5640481 107712 1122)) (quadraticTree 6 9643777 143616 1122))) (quadraticTree 8 21097153 215424 1122)) (quadraticTree 9 112867777 502656 1122))
theorem rank_eq_65_36 : buildWUTables 65 36 = (baseRank_65_36, tailRank_65_36) := by
  decide +kernel
private theorem baseStats_65_36 : tailBase 65 36 = (36465, 1654576, 1364352, 81388384) := by decide +kernel
private theorem plateStats_65_36 : tailPlate 65 36 = (1122, 48433) := by decide +kernel
theorem groupStats_248_65_36 : statsWU 248 65 36 = (242913, 33963688, 10276024, 5720205832) :=
  statsWU_of_cached (by decide) baseStats_65_36 plateStats_65_36 (by decide +kernel)
theorem groupStats_249_65_36 : statsWU 249 65 36 = (244035, 34243066, 10324457, 5789770954) :=
  statsWU_of_cached (by decide) baseStats_65_36 plateStats_65_36 (by decide +kernel)
theorem groupStats_250_65_36 : statsWU 250 65 36 = (245157, 34523566, 10372890, 5859895954) :=
  statsWU_of_cached (by decide) baseStats_65_36 plateStats_65_36 (by decide +kernel)
theorem groupStats_251_65_36 : statsWU 251 65 36 = (246279, 34805188, 10421323, 5930583076) :=
  statsWU_of_cached (by decide) baseStats_65_36 plateStats_65_36 (by decide +kernel)
theorem groupStats_258_65_36 : statsWU 258 65 36 = (254133, 36807958, 10760354, 6441320842) :=
  statsWU_of_cached (by decide) baseStats_65_36 plateStats_65_36 (by decide +kernel)
theorem groupStats_259_65_36 : statsWU 259 65 36 = (255255, 37098556, 10808787, 6516585724) :=
  statsWU_of_cached (by decide) baseStats_65_36 plateStats_65_36 (by decide +kernel)

def baseRank_82_38 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1754 3545 5378) (quad 8956 12610 16341 21809)) (n (quad 27386 33075 40488 48042) (quad 55739 65145 74721 84468))) (n (n (quad 95906 107540 119370 132870) (quad 146589 160526 176109 191931)) (n (quad 207990 225668 243602 261789) (quad 281565 301611 321923 343791)))) (n (n (n (quad 365940 388365 412310 436544) (quad 461061 487059 513351 539930)) (n (quad 567949 596265 624872 654876) (quad 685181 715778 747731 779985))) (n (n (quad 812535 846395 880560 915019) (quad 950747 986778 1023107 1060658)) (n (quad 1098516 1136670 1176005 1215645) (quad 1255585 1296659 1338042 1379723))))) (n (n (n (n (quad 1422497 1465578 1508961 1553390) (quad 1598130 1643170 1689215 1735569)) (n (quad 1782227 1829843 1877772 1926003) (quad 1975151 2024610 2074375 2125010))) (n (n (quad 2175960 2227214 2279297 2331693) (quad 2384397 2437883 2491686 2545795)) (n (quad 2600645 2655810 2711285 2767454) (quad 2823942 2880738 2938187 2995953)))) (n (n (n (quad 3054031 3112715 3171720 3231035) (quad 3290915 3351114 3411627 3472658)) (n (quad 3534012 3595678 3657821 3720285) (quad 3783065 3846275 3909810 3973659))) (n (n (quad 4037897 4102458 4167337 4232558) (quad 4298106 4363970 4430135 4496626)) (n (quad 4563392 4630458 4697810 4765436) (quad 4833322 4901494 4969900 5038566)))))) (n (n (n (n (n (quad 5107479 5176626 5245995 5315574) (quad 5385351 5455315 5525455 5595760)) (n (quad 5666220 5736825 5807565 5878431) (quad 5949414 6020505 6091696 6162979))) (n (n (quad 6234346 6305790 6377304 6448881) (quad 6520515 6592200 6663930 6735700)) (n (quad 6807505 6879340 6951201 7023084) (quad 7094985 7166901 7238829 7310766)))) (n (n (n (quad 7382710 7454659 7526611 7598565) (quad 7670520 7742475 7814430 7886385)) (n (quad 7958340 8030295 8102250 8174205) (quad 8246160 8318115 8390070 8462025))) (quadraticTree 4 8533980 71955 0))) (quadraticTree 6 9685260 71955 0))) (quadraticTree 8 14290380 71955 0)) (quadraticTree 9 32710860 71955 0))
def tailRank_82_38 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45149 49557 54277 59324) (quad 64710 70450 76556 83044))) (n (n (quad 89925 97216 104928 113078) (quad 121677 130742 140284 150320)) (n (quad 160861 171924 183520 195666) (quad 208373 221658 235532 250012))))) (n (n (n (n (quad 265109 280840 297216 314254) (quad 331965 350366 369468 389288)) (n (quad 409837 431132 453184 476010) (quad 499621 524034 549260 575316))) (n (n (quad 602213 629968 658592 688102) (quad 718509 749830 782076 815264)) (n (quad 849405 884516 920608 957698) (quad 995797 1034922 1075084 1116300)))) (n (n (n (quad 1158581 1201944 1246400 1291966) (quad 1338653 1386478 1435452 1485592)) (n (quad 1536909 1589420 1643136 1698074) (quad 1754245 1811666 1870348 1930308))) (n (n (quad 1991557 2054112 2117984 2183190) (quad 2249741 2317654 2386940 2457615)) (n (quad 2529691 2603183 2678103 2754466) (quad 2832284 2911571 2992340 3074604)))))) (n (n (n (n (n (quad 3158376 3243669 3330495 3418866) (quad 3508794 3600290 3693365 3788030)) (n (quad 3884295 3982170 4081665 4182789) (quad 4285551 4389960 4496024 4603751))) (n (n (quad 4713149 4824225 4936986 5051439) (quad 5167590 5285445 5405010 5526290)) (n (quad 5649290 5774015 5900469 6028656) (quad 6158580 6290244 6423651 6558804)))) (n (n (n (quad 6695705 6834356 6974759 7116915) (quad 7260825 7406490 7553910 7703085)) (n (quad 7854015 8006700 8161140 8317335) (quad 8475285 8634990 8796450 8959665))) (quadraticTree 4 9124635 166725 1755))) (quadraticTree 6 12002835 194805 1755))) (quadraticTree 8 28008435 307125 1755)) (quadraticTree 9 163915635 756405 1755))
theorem rank_eq_82_38 : buildWUTables 82 38 = (baseRank_82_38, tailRank_82_38) := by
  decide +kernel
private theorem baseStats_82_38 : tailBase 82 38 = (71955, 4130100, 3393910, 256826700) := by decide +kernel
private theorem plateStats_82_38 : tailPlate 82 38 = (1755, 95420) := by decide +kernel
theorem groupStats_233_82_38 : statsWU 233 82 38 = (338715, 46144800, 17897750, 7387721640) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_234_82_38 : statsWU 234 82 38 = (340470, 46555470, 17993170, 7483818420) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_235_82_38 : statsWU 235 82 38 = (342225, 46967895, 18088590, 7580738295) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_236_82_38 : statsWU 236 82 38 = (343980, 47382075, 18184010, 7678484775) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_237_82_38 : statsWU 237 82 38 = (345735, 47798010, 18279430, 7777061370) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_238_82_38 : statsWU 238 82 38 = (347490, 48215700, 18374850, 7876471590) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_239_82_38 : statsWU 239 82 38 = (349245, 48635145, 18470270, 7976718945) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_241_82_38 : statsWU 241 82 38 = (352755, 49479300, 18661110, 8179739100) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_244_82_38 : statsWU 244 82 38 = (358020, 50758695, 18947370, 8490635595) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_245_82_38 : statsWU 245 82 38 = (359775, 51188670, 19042790, 8595979470) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_246_82_38 : statsWU 246 82 38 = (361530, 51620400, 19138210, 8702185050) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_257_82_38 : statsWU 257 82 38 = (380835, 56485260, 20187830, 9928322820) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_258_82_38 : statsWU 258 82 38 = (382590, 56938050, 20283250, 10045142640) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_259_82_38 : statsWU 259 82 38 = (384345, 57392595, 20378670, 10162869795) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_260_82_38 : statsWU 260 82 38 = (386100, 57848895, 20474090, 10281507795) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_261_82_38 : statsWU 261 82 38 = (387855, 58306950, 20569510, 10401060150) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_262_82_38 : statsWU 262 82 38 = (389610, 58766760, 20664930, 10521530370) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_263_82_38 : statsWU 263 82 38 = (391365, 59228325, 20760350, 10642921965) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_264_82_38 : statsWU 264 82 38 = (393120, 59691645, 20855770, 10765238445) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_266_82_38 : statsWU 266 82 38 = (396630, 60623550, 21046610, 11012660100) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_271_82_38 : statsWU 271 82 38 = (405405, 62984025, 21523710, 11647645425) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_272_82_38 : statsWU 272 82 38 = (407160, 63461385, 21619130, 11777487345) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_279_82_38 : statsWU 279 82 38 = (419445, 66852045, 22287070, 12713358645) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_280_82_38 : statsWU 280 82 38 = (421200, 67343445, 22382490, 12850950645) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_283_82_38 : statsWU 283 82 38 = (426465, 68828175, 22668750, 13269648015) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_284_82_38 : statsWU 284 82 38 = (428220, 69326595, 22764170, 13411199295) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_285_82_38 : statsWU 285 82 38 = (429975, 69826770, 22859590, 13553749170) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_286_82_38 : statsWU 286 82 38 = (431730, 70328700, 22955010, 13697301150) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_287_82_38 : statsWU 287 82 38 = (433485, 70832385, 23050430, 13841858745) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_288_82_38 : statsWU 288 82 38 = (435240, 71337825, 23145850, 13987425465) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_289_82_38 : statsWU 289 82 38 = (436995, 71845020, 23241270, 14134004820) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_290_82_38 : statsWU 290 82 38 = (438750, 72353970, 23336690, 14281600320) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_291_82_38 : statsWU 291 82 38 = (440505, 72864675, 23432110, 14430215475) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_292_82_38 : statsWU 292 82 38 = (442260, 73377135, 23527530, 14579853795) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_293_82_38 : statsWU 293 82 38 = (444015, 73891350, 23622950, 14730518790) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_294_82_38 : statsWU 294 82 38 = (445770, 74407320, 23718370, 14882213970) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)

def baseRank_83_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1805 3650 5535) (quad 9221 12984 16824 22458)) (n (quad 28203 34059 41699 49481) (quad 57405 67100 76965 87000))) (n (n (quad 98790 110775 122955 136871) (quad 151004 165354 181418 197718)) (n (quad 214254 232479 250956 269685) (quad 290075 310730 331650 354200)))) (n (n (n (quad 377025 400125 424821 449799) (quad 475059 501878 528983 556374)) (n (quad 585284 614481 643965 674926) (quad 706173 737708 770677 803932))) (n (n (quad 837475 872410 907630 943139) (quad 979997 1017140 1054572 1093311)) (n (quad 1132334 1171647 1212224 1253085) (quad 1294236 1336609 1379265 1422212))))) (n (n (n (n (quad 1466338 1510747 1555447 1601284) (quad 1647403 1693814 1741319 1789106)) (n (quad 1837185 1886316 1935728 1985433) (quad 2036147 2087142 2138430 2190685))) (n (n (quad 2243220 2296049 2349802 2403835) (quad 2458162 2513371 2568859 2624642)) (n (quad 2681264 2738165 2795361 2853354) (quad 2911625 2970192 3029513 3089112)))) (n (n (n (quad 3149007 3209614 3270498 3331679) (quad 3393529 3455656 3518080 3581131)) (n (quad 3644458 3708083 3772292 3836777) (quad 3901560 3966885 4032485 4098384))) (n (n (quad 4164782 4231455 4298427 4365856) (quad 4433559 4501562 4569979 4638670)) (n (quad 4707661 4777024 4846660 4916597) (quad 4986863 5057402 5128242 5199369)))))) (n (n (n (n (n (quad 5270769 5342429 5414336 5486477) (quad 5558840 5631413 5704184 5777142)) (n (quad 5850276 5923575 5997029 6070628) (quad 6144362 6218222 6292199 6366284))) (n (n (quad 6440469 6514746 6589107 6663545) (quad 6738053 6812624 6887252 6961931)) (n (quad 7036655 7111419 7186218 7261047) (quad 7335902 7410779 7485674 7560584)))) (n (n (n (quad 7635506 7710437 7785375 7860318) (quad 7935264 8010212 8085161 8160110)) (n (quad 8235059 8310008 8384957 8459906) (quad 8534855 8609804 8684753 8759702))) (quadraticTree 4 8834651 74949 0))) (quadraticTree 6 10033835 74949 0))) (quadraticTree 8 14830571 74949 0)) (quadraticTree 9 34017515 74949 0))
def tailRank_83_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64737 70492 76619 83132))) (n (n (quad 90045 97372 105128 113326) (quad 121981 131107 140718 150828)) (n (quad 161452 172603 184296 196545) (quad 209364 222767 236769 251383))))) (n (n (n (n (quad 266624 282506 299043 316249) (quad 334139 352726 372025 392050)) (n (quad 412815 434334 456622 479692) (quad 503559 528237 553740 580082))) (n (n (quad 607278 635341 664286 694127) (quad 724878 756553 789167 822733)) (n (quad 857266 892780 929289 966807) (quad 1005349 1044928 1085559 1127256)))) (n (n (n (quad 1170033 1213904 1258884 1304986) (quad 1352225 1400615 1450170 1500904)) (n (quad 1552832 1605967 1660324 1715917) (quad 1772760 1830867 1890253 1950931))) (n (n (quad 2012916 2076222 2140863 2206853) (quad 2274207 2342938 2413061 2484590)) (n (quad 2557539 2631922 2707754 2785048) (quad 2863819 2944081 3025848 3109134)))))) (n (n (n (n (n (quad 3193953 3280318 3368242 3457738) (quad 3548818 3641494 3735778 3831681)) (n (quad 3929214 4028388 4129213 4231699) (quad 4335856 4441693 4549219 4658443))) (n (n (quad 4769373 4882017 4996383 5112478) (quad 5230309 5349883 5471206 5594284)) (n (quad 5719123 5845728 5974104 6104256) (quad 6236188 6369904 6505408 6642703)))) (n (n (n (quad 6781792 6922678 7065363 7209849) (quad 7356138 7504231 7654129 7805833)) (n (quad 7959343 8114659 8271781 8430709) (quad 8591443 8753983 8918329 9084481))) (quadraticTree 4 9252439 169764 1806))) (quadraticTree 6 12185383 198660 1806))) (quadraticTree 8 28540519 314244 1806)) (quadraticTree 9 167934823 776580 1806))
theorem rank_eq_83_41 : buildWUTables 83 41 = (baseRank_83_41, tailRank_83_41) := by
  decide +kernel
private theorem baseStats_83_41 : tailBase 83 41 = (74949, 4356373, 3591231, 274254043) := by decide +kernel
private theorem plateStats_83_41 : tailPlate 83 41 = (1806, 99631) := by decide +kernel
theorem groupStats_231_83_41 : statsWU 231 83 41 = (344043, 46604131, 18436250, 7404975949) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_232_83_41 : statsWU 232 83 41 = (345849, 47023123, 18535881, 7502182093) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_233_83_41 : statsWU 233 83 41 = (347655, 47443921, 18635512, 7600228027) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_234_83_41 : statsWU 234 83 41 = (349461, 47866525, 18735143, 7699117363) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_235_83_41 : statsWU 235 83 41 = (351267, 48290935, 18834774, 7798853713) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_240_83_41 : statsWU 240 83 41 = (360297, 50440075, 19332929, 8310367093) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_244_83_41 : statsWU 244 83 41 = (367521, 52191895, 19731453, 8735192473) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_245_83_41 : statsWU 245 83 41 = (369327, 52634365, 19831084, 8843597623) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_246_83_41 : statsWU 246 83 41 = (371133, 53078641, 19930715, 8952889519) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_247_83_41 : statsWU 247 83 41 = (372939, 53524723, 20030346, 9063071773) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_248_83_41 : statsWU 248 83 41 = (374745, 53972611, 20129977, 9174147997) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_249_83_41 : statsWU 249 83 41 = (376551, 54422305, 20229608, 9286121803) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_250_83_41 : statsWU 250 83 41 = (378357, 54873805, 20329239, 9398996803) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_251_83_41 : statsWU 251 83 41 = (380163, 55327111, 20428870, 9512776609) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_252_83_41 : statsWU 252 83 41 = (381969, 55782223, 20528501, 9627464833) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_253_83_41 : statsWU 253 83 41 = (383775, 56239141, 20628132, 9743065087) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_255_83_41 : statsWU 255 83 41 = (387387, 57158395, 20827394, 9977016133) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_256_83_41 : statsWU 256 83 41 = (389193, 57620731, 20927025, 10095374149) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_257_83_41 : statsWU 257 83 41 = (390999, 58084873, 21026656, 10214658643) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_258_83_41 : statsWU 258 83 41 = (392805, 58550821, 21126287, 10334873227) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_259_83_41 : statsWU 259 83 41 = (394611, 59018575, 21225918, 10456021513) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_264_83_41 : statsWU 264 83 41 = (403641, 61384435, 21724073, 11075894893) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_265_83_41 : statsWU 265 83 41 = (405447, 61863025, 21823704, 11202721243) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_266_83_41 : statsWU 266 83 41 = (407253, 62343421, 21923335, 11330506579) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_267_83_41 : statsWU 267 83 41 = (409059, 62825623, 22022966, 11459254513) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_268_83_41 : statsWU 268 83 41 = (410865, 63309631, 22122597, 11588968657) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_269_83_41 : statsWU 269 83 41 = (412671, 63795445, 22222228, 11719652623) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_271_83_41 : statsWU 271 83 41 = (416283, 64772491, 22421490, 11983944469) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_272_83_41 : statsWU 272 83 41 = (418089, 65263723, 22521121, 12117559573) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_273_83_41 : statsWU 273 83 41 = (419895, 65756761, 22620752, 12252158947) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_274_83_41 : statsWU 274 83 41 = (421701, 66251605, 22720383, 12387746203) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_275_83_41 : statsWU 275 83 41 = (423507, 66748255, 22820014, 12524324953) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_276_83_41 : statsWU 276 83 41 = (425313, 67246711, 22919645, 12661898809) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_277_83_41 : statsWU 277 83 41 = (427119, 67746973, 23019276, 12800471383) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_278_83_41 : statsWU 278 83 41 = (428925, 68249041, 23118907, 12940046287) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_279_83_41 : statsWU 279 83 41 = (430731, 68752915, 23218538, 13080627133) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_280_83_41 : statsWU 280 83 41 = (432537, 69258595, 23318169, 13222217533) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_281_83_41 : statsWU 281 83 41 = (434343, 69766081, 23417800, 13364821099) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_282_83_41 : statsWU 282 83 41 = (436149, 70275373, 23517431, 13508441443) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_283_83_41 : statsWU 283 83 41 = (437955, 70786471, 23617062, 13653082177) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_285_83_41 : statsWU 285 83 41 = (441567, 71814085, 23816324, 13945439263) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_286_83_41 : statsWU 286 83 41 = (443373, 72330601, 23915955, 14093162839) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_287_83_41 : statsWU 287 83 41 = (445179, 72848923, 24015586, 14241921253) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_288_83_41 : statsWU 288 83 41 = (446985, 73369051, 24115217, 14391718117) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_289_83_41 : statsWU 289 83 41 = (448791, 73890985, 24214848, 14542557043) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_290_83_41 : statsWU 290 83 41 = (450597, 74414725, 24314479, 14694441643) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_291_83_41 : statsWU 291 83 41 = (452403, 74940271, 24414110, 14847375529) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_292_83_41 : statsWU 292 83 41 = (454209, 75467623, 24513741, 15001362313) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)

def baseRank_84_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1848 3737 5666) (quad 9439 13291 17220 22986)) (n (quad 28866 34857 42675 50639) (quad 58745 68665 78760 89025))) (n (n (quad 101088 113352 125811 140049) (quad 154511 169190 185626 202306)) (n (quad 219222 237870 256779 275940) (quad 296805 317945 339350 362428)))) (n (n (n (quad 385792 409431 434709 460281) (quad 486135 513591 541346 569387)) (n (quad 598990 628894 659085 690795) (quad 722806 755104 788878 822953))) (n (n (quad 857315 893110 929206 965589) (quad 1003362 1041436 1079797 1119505)) (n (quad 1159514 1199810 1241410 1283311) (quad 1325499 1368948 1412698 1456735))))) (n (n (n (n (quad 1501990 1547546 1593389 1640407) (quad 1687726 1735332 1784070 1833109)) (n (quad 1882435 1932850 1983566 2034569) (quad 2086618 2138968 2191605 2245245))) (n (n (quad 2299186 2353414 2408602 2464091) (quad 2519867 2576560 2633554 2690835)) (n (quad 2748990 2807446 2866189 2925763) (quad 2985638 3045800 3106750 3168001)))) (n (n (n (quad 3229539 3291822 3354406 3417277) (quad 3480850 3544724 3608885 3673705)) (n (quad 3738826 3804234 3870258 3936583) (quad 4003195 4070380 4137866 4205639))) (n (n (quad 4273942 4342546 4411437 4480815) (quad 4550494 4620460 4690870 4761581)) (n (quad 4832579 4903978 4975678 5047665) (quad 5120010 5192656 5265589 5338837)))))) (n (n (n (n (n (quad 5412386 5486222 5560331 5634700) (quad 5709316 5784166 5859238 5934520)) (n (quad 6010000 6085667 6161510 6237518) (quad 6313681 6389989 6466432 6543001))) (n (n (quad 6619687 6696481 6773375 6850361) (quad 6927431 7004578 7081795 7159075)) (n (quad 7236412 7313800 7391233 7468706) (quad 7546214 7623752 7701316 7778902)))) (n (n (n (quad 7856506 7934125 8011756 8089396) (quad 8167043 8244695 8322350 8400007)) (n (quad 8477665 8555323 8632981 8710639) (quad 8788297 8865955 8943613 9021271))) (quadraticTree 4 9098929 77658 0))) (quadraticTree 6 10341457 77658 0))) (quadraticTree 8 15311569 77658 0)) (quadraticTree 9 35192017 77658 0))
def tailRank_84_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64739 70496 76626 83143))) (n (n (quad 90061 97395 105159 113367) (quad 122034 131174 140801 150930)) (n (quad 161575 172750 184470 196749) (quad 209601 223041 237083 251741))))) (n (n (n (n (quad 267030 282964 299557 316824) (quad 334779 353436 372810 392915)) (n (quad 413765 435375 457759 480931) (quad 504906 529698 555321 581790))) (n (n (quad 609119 637322 666414 696409) (quad 727321 759165 791955 825705)) (n (quad 860430 896144 932861 970596) (quad 1009363 1049176 1090050 1131999)))) (n (n (n (quad 1175037 1219179 1264439 1310831) (quad 1358370 1407070 1456945 1508010)) (n (quad 1560279 1613766 1668486 1724453) (quad 1781681 1840185 1899979 1961077))) (n (n (quad 2023494 2087244 2152341 2218800) (quad 2286635 2355860 2426490 2498539)) (n (quad 2572021 2646951 2723343 2801211) (quad 2880570 2961434 3043817 3127734)))))) (n (n (n (n (n (quad 3213199 3300226 3388829 3479021) (quad 3570815 3664224 3759260 3855935)) (n (quad 3954261 4054249 4155910 4259255) (quad 4364294 4471037 4579494 4689674))) (n (n (quad 4801586 4915239 5030641 5147800) (quad 5266724 5387420 5509895 5634156)) (n (quad 5760209 5888060 6017715 6149179) (quad 6282457 6417554 6554474 6693221)))) (n (n (n (quad 6833799 6976211 7120460 7266549) (quad 7414480 7564255 7715876 7869344)) (n (quad 8024660 8181825 8340839 8501702) (quad 8664414 8828975 8995385 9163644))) (quadraticTree 4 9333752 171957 1849))) (quadraticTree 6 12306944 201541 1849))) (quadraticTree 8 28933152 319877 1849)) (quadraticTree 9 171173024 793221 1849))
theorem rank_eq_84_44 : buildWUTables 84 44 = (baseRank_84_44, tailRank_84_44) := by
  decide +kernel
private theorem baseStats_84_44 : tailBase 84 44 = (77658, 4568879, 3766714, 291126899) := by decide +kernel
private theorem plateStats_84_44 : tailPlate 84 44 = (1849, 103243) := by decide +kernel
theorem groupStats_279_84_44 : statsWU 279 84 44 = (440062, 70345205, 24002342, 13389675873) :=
  statsWU_of_cached (by decide) baseStats_84_44 plateStats_84_44 (by decide +kernel)
theorem groupStats_280_84_44 : statsWU 280 84 44 = (441911, 70862925, 24105585, 13534637473) :=
  statsWU_of_cached (by decide) baseStats_84_44 plateStats_84_44 (by decide +kernel)
theorem groupStats_281_84_44 : statsWU 281 84 44 = (443760, 71382494, 24208828, 13680636362) :=
  statsWU_of_cached (by decide) baseStats_84_44 plateStats_84_44 (by decide +kernel)
theorem groupStats_282_84_44 : statsWU 282 84 44 = (445609, 71903912, 24312071, 13827676238) :=
  statsWU_of_cached (by decide) baseStats_84_44 plateStats_84_44 (by decide +kernel)
theorem groupStats_283_84_44 : statsWU 283 84 44 = (447458, 72427179, 24415314, 13975760799) :=
  statsWU_of_cached (by decide) baseStats_84_44 plateStats_84_44 (by decide +kernel)
theorem groupStats_284_84_44 : statsWU 284 84 44 = (449307, 72952295, 24518557, 14124893743) :=
  statsWU_of_cached (by decide) baseStats_84_44 plateStats_84_44 (by decide +kernel)
theorem groupStats_285_84_44 : statsWU 285 84 44 = (451156, 73479260, 24621800, 14275078768) :=
  statsWU_of_cached (by decide) baseStats_84_44 plateStats_84_44 (by decide +kernel)

def baseRank_101_46 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2631 5307 8036) (quad 13384 18827 24366 32516)) (n (quad 40802 49230 60253 71455) (quad 82838 96801 110980 125379))) (n (n (quad 142338 159549 177015 197019) (quad 217308 237884 260973 284377)) (n (quad 308097 334302 360849 387738) (quad 417081 446790 476864 509358)))) (n (n (n (quad 542239 575505 611154 647208) (quad 683664 722463 761682 801317)) (n (quad 843252 885619 928413 973461) (quad 1018950 1064874 1113003 1161579))) (n (n (quad 1210596 1261767 1313391 1365460) (quad 1419633 1474262 1529342 1586472)) (n (quad 1644064 1702108 1762152 1822658) (quad 1883622 1946529 2009904 2073735))))) (n (n (n (n (quad 2139459 2205648 2272299 2340784) (quad 2409740 2479155 2550354 2622021)) (n (quad 2694153 2768010 2842341 2917134) (quad 2993602 3070541 3147948 3226971))) (n (n (quad 3306471 3386436 3467967 3549972) (quad 3632448 3716431 3800894 3885825)) (n (quad 3972213 4059078 4146417 4235154) (quad 4324374 4414065 4505104 4596623)))) (n (n (n (quad 4688619 4781904 4875675 4969920) (quad 5065404 5161371 5257818 5355445)) (n (quad 5453561 5552154 5651877 5752086) (quad 5852778 5954541 6056796 6159531))) (n (n (quad 6263287 6367532 6472263 6577956) (quad 6684144 6790815 6898398 7006473)) (n (quad 7115037 7224454 7334369 7444770) (quad 7555974 7667673 7779864 7892799)))))) (n (n (n (n (n (quad 8006235 8120160 8234779 8349896) (quad 8465508 8581755 8698506 8815749)) (n (quad 8933577 9051906 9170733 9290086) (quad 9409946 9530301 9651132 9772468))) (n (n (quad 9894249 10016504 10139215 10262369) (quad 10385948 10509982 10634410 10759262)) (n (quad 10884521 11010173 11136201 11262636) (quad 11389416 11516572 11644088 11771949)))) (n (n (n (quad 11900140 12028646 12157453 12286547) (quad 12415914 12545541 12675415 12805523)) (n (quad 12935853 13066393 13197131 13328056) (quad 13459157 13590423 13721844 13853410))) (n (n (quad 13985111 14116938 14248882 14380934) (quad 14513086 14645330 14777658 14910063)) (n (quad 15042538 15175076 15307671 15440317) (quad 15573008 15705739 15838505 15971301))))) (n (n (n (n (quad 16104123 16236967 16369829 16502706) (quad 16635595 16768493 16901398 17034308)) (n (quad 17167221 17300136 17433052 17565968) (quad 17698884 17831800 17964716 18097632))) (quadraticTree 4 18230548 132916 0)) (quadraticTree 5 20357204 132916 0)))) (quadraticTree 8 24610516 132916 0)) (quadraticTree 9 58637012 132916 0))
def tailRank_101_46 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90099 97458 105256 113510) (quad 122235 131449 141166 151405)) (n (quad 162180 173510 185409 197897) (quad 210987 224700 239049 254055))))) (n (n (n (n (quad 269731 286099 303171 320969) (quad 339506 358803 378873 399738)) (n (quad 421410 443911 467254 491460) (quad 516542 542522 569412 597234))) (n (n (quad 626001 655734 686446 718159) (quad 750885 784646 819455 855333)) (n (quad 892293 930357 969537 1009855) (quad 1051324 1093965 1137791 1182824)))) (n (n (n (quad 1229076 1276569 1325316 1375338) (quad 1426648 1479268 1533210 1588496)) (n (quad 1645139 1703160 1762572 1823397) (quad 1885647 1949344 2014501 2081139))) (n (n (quad 2149271 2218919 2290095 2362821) (quad 2437110 2512983 2590453 2669542)) (n (quad 2750262 2832635 2916674 3002400) (quad 3089826 3178974 3269856 3362494)))))) (n (n (n (n (n (quad 3456901 3553098 3651098 3750923) (quad 3852585 3956106 4061499 4168785)) (n (quad 4277977 4389097 4502157 4617179) (quad 4734176 4853169 4974171 5097203))) (n (n (quad 5222278 5349416 5478631 5609942) (quad 5743363 5878913 6016606 6156460)) (n (quad 6298490 6442713 6589144 6737800) (quad 6888696 7041848 7197272 7354983)))) (n (n (n (quad 7514996 7677326 7841987 8008993) (quad 8178358 8350095 8524217 8700737)) (n (quad 8879667 9061019 9244805 9431036) (quad 9619723 9810877 10004508 10200626))) (n (n (quad 10399241 10600362 10803998 11010158) (quad 11218850 11430082 11643862 11860197)) (n (quad 12079094 12300560 12524601 12751223) (quad 12980432 13212233 13446631 13683631))))) (n (n (n (n (quad 13923237 14165453 14410283 14657730) (quad 14907797 15160487 15415802 15673744)) (n (quad 15934315 16197516 16463348 16731812) (quad 17002908 17276636 17552996 17831988))) (quadraticTree 4 18113612 284256 2632)) (quadraticTree 5 22977548 326368 2632)))) (quadraticTree 8 34726796 410592 2632)) (quadraticTree 9 225746828 1084384 2632))
theorem rank_eq_101_46 : buildWUTables 101 46 = (baseRank_101_46, tailRank_101_46) := by
  decide +kernel
private theorem baseStats_101_46 : tailBase 101 46 = (132916, 9415980, 7723980, 722286600) := by decide +kernel
private theorem plateStats_101_46 : tailPlate 101 46 = (2632, 176156) := by decide +kernel
theorem groupStats_272_101_46 : statsWU 272 101 46 = (585620, 93845276, 38022812, 17584378840) :=
  statsWU_of_cached (by decide) baseStats_101_46 plateStats_101_46 (by decide +kernel)

def baseRank_102_49 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2699 5446 8244) (quad 13734 19320 25003 33370)) (n (quad 41877 50525 61846 73348) (quad 85032 99375 113937 128719))) (n (n (quad 146143 163821 181754 202309) (quad 223150 244278 268005 292047)) (n (quad 316405 343336 370608 398222) (quad 428380 458902 489789 523188)))) (n (n (n (quad 556971 591139 627784 664830) (quad 702278 742165 782467 823185)) (n (quad 866301 909843 953812 1000135) (quad 1046892 1094084 1143583 1193521))) (n (n (quad 1243899 1296534 1349610 1403129) (quad 1458853 1515020 1571631 1630396)) (n (quad 1689603 1749257 1811010 1873207) (quad 1935850 2000541 2065674 2131256))))) (n (n (n (n (quad 2198831 2266850 2335317 2405726) (quad 2476577 2547879 2621068 2694701)) (n (quad 2768784 2844703 2921064 2997878) (quad 3076473 3155512 3235003 3316224))) (n (n (quad 3397887 3480005 3563798 3648035) (quad 3732726 3819041 3905798 3993012)) (n (quad 4081795 4171022 4260705 4351906) (quad 4443549 4535651 4629216 4723225)))) (n (n (n (quad 4817692 4913571 5009892 5106674) (quad 5204813 5303396 5402439 5502788)) (n (quad 5603579 5704833 5807338 5910287) (quad 6013698 6118309 6223362 6328880))) (n (n (quad 6435543 6542650 6650221 6758886) (quad 6867993 6977567 7088180 7199237)) (n (quad 7310760 7423271 7536224 7649646) (quad 7764001 7878800 7994067 8110216)))))) (n (n (n (n (n (quad 8226807 8343869 8461758 8580091) (quad 8698894 8818473 8938494 9058988)) (n (quad 9180203 9301862 9423993 9546794) (quad 9670037 9793755 9918088 10042865))) (n (n (quad 10168116 10293931 10420188 10546922) (quad 10674165 10801852 10930015 11058636)) (n (quad 11187700 11317189 11447136 11577475) (quad 11708239 11839411 11970975 12102915)))) (n (n (n (quad 12235215 12367860 12500835 12634125) (quad 12767716 12901594 13035745 13170156)) (n (quad 13304814 13439706 13574820 13710144) (quad 13845666 13981375 14117260 14253310))) (n (n (quad 14389515 14525865 14662350 14798961) (quad 14935689 15072525 15209461 15346489)) (n (quad 15483601 15620790 15758049 15895371) (quad 16032750 16170180 16307655 16445170))))) (n (n (n (n (quad 16582720 16720300 16857906 16995534) (quad 17133180 17270841 17408514 17546196)) (n (quad 17683885 17821579 17959276 18096975) (quad 18234675 18372375 18510075 18647775))) (quadraticTree 4 18785475 137700 0)) (quadraticTree 5 20988675 137700 0)))) (quadraticTree 8 25395075 137700 0)) (quadraticTree 9 60646275 137700 0))
def tailRank_102_49 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113525) (quad 122262 131491 141230 151495)) (n (quad 162305 173675 185625 198170) (quad 211329 225118 239556 254658))))) (n (n (n (n (quad 270444 286929 304132 322069) (quad 340759 360217 380463 401512)) (n (quad 423383 446092 469658 494096) (quad 519426 545663 572826 600931))) (n (n (quad 629997 660039 691077 723126) (quad 756205 790330 825520 861790)) (n (quad 899160 937645 977264 1018033) (quad 1059971 1103093 1147419 1192964)))) (n (n (n (quad 1239747 1287784 1337094 1387692) (quad 1439598 1492827 1547398 1603327)) (n (quad 1660633 1719331 1779441 1840978) (quad 1903961 1968406 2034332 2101754))) (n (n (quad 2170692 2241161 2313180 2386765) (quad 2461935 2538705 2617095 2697120)) (n (quad 2778799 2862148 2947186 3033928) (quad 3122394 3212599 3304562 3398299)))))) (n (n (n (n (n (quad 3493829 3591167 3690333 3791342) (quad 3894213 3998962 4105608 4214166)) (n (quad 4324656 4437093 4551496 4667881) (quad 4786267 4906669 5029107 5153596))) (n (n (quad 5280155 5408800 5539550 5672420) (quad 5807430 5944595 6083934 6225463)) (n (quad 6369200 6515161 6663364 6813825) (quad 6966561 7121589 7278925 7438585)))) (n (n (n (quad 7600585 7764940 7931665 8100775) (quad 8272284 8446206 8622555 8801344)) (n (quad 8982586 9166294 9352480 9541156) (quad 9732334 9926025 10122240 10320990))) (n (n (quad 10522285 10726135 10932550 11141539) (quad 11353111 11567275 11784039 12003411)) (n (quad 12225399 12450010 12677251 12907129) (quad 13139650 13374820 13612645 13853130))))) (n (n (n (n (quad 14096280 14342100 14590594 14841766) (quad 15095620 15352159 15611386 15873304)) (n (quad 16137915 16405221 16675224 16947925) (quad 17223325 17501425 17782225 18065725))) (quadraticTree 4 18351925 288900 2700)) (quadraticTree 5 23298325 332100 2700)))) (quadraticTree 8 35264725 418500 2700)) (quadraticTree 9 230528725 1109700 2700))
theorem rank_eq_102_49 : buildWUTables 102 49 = (baseRank_102_49, tailRank_102_49) := by
  decide +kernel
private theorem baseStats_102_49 : tailBase 102 49 = (137700, 9856125, 8116125, 763673625) := by decide +kernel
private theorem plateStats_102_49 : tailPlate 102 49 = (2700, 183025) := by decide +kernel
theorem groupStats_303_102_49 : statsWU 303 102 49 = (683100, 120299625, 45087175, 24982978725) :=
  statsWU_of_cached (by decide) baseStats_102_49 plateStats_102_49 (by decide +kernel)
theorem groupStats_304_102_49 : statsWU 304 102 49 = (685800, 121120425, 45270200, 25232501925) :=
  statsWU_of_cached (by decide) baseStats_102_49 plateStats_102_49 (by decide +kernel)

def baseRank_103_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2755 5560 8415) (quad 14021 19724 25524 34068)) (n (quad 42753 51579 63139 74881) (quad 86805 101450 116315 131400))) (n (n (quad 149190 167235 185535 206521) (quad 227794 249354 273578 298118)) (n (quad 322974 350469 378306 406485) (quad 437275 468430 499950 534050)))) (n (n (n (quad 568535 603405 640821 678639) (quad 716859 757588 798733 840294)) (n (quad 884324 928781 973665 1020975) (quad 1068720 1116900 1167460 1218460))) (n (n (quad 1269900 1323671 1377884 1432539) (quad 1489473 1546849 1604667 1664712)) (n (quad 1725198 1786127 1849230 1912774) (quad 1976761 2042870 2109419 2176412))))) (n (n (n (n (quad 2245474 2314976 2384922 2456885) (quad 2529287 2602134 2676945 2752195)) (n (quad 2827890 2905497 2983542 3062033) (quad 3142383 3223171 3304405 3387446))) (n (n (quad 3470924 3554849 3640528 3726644) (quad 3813207 3901472 3990173 4079322)) (n (quad 4170120 4261354 4353036 4446315) (quad 4540029 4634192 4729899 4826041)))) (n (n (n (quad 4922632 5020715 5119232 5218199) (quad 5318605 5419445 5520735 5623412)) (n (quad 5726522 5830083 5934978 6040306) (quad 6146085 6253146 6360639 6468584))) (n (n (quad 6577758 6687364 6797422 6908657) (quad 7020323 7132442 7245685 7359359)) (n (quad 7473486 7588685 7704314 7820397) (quad 7937499 8055031 8173017 8291970)))))) (n (n (n (n (n (quad 8411352 8531189 8651940 8773120) (quad 8894755 9017252 9140177 9263558)) (n (quad 9387748 9512366 9637440 9763271) (quad 9889529 10016244 10143663 10271509))) (n (n (quad 10399812 10528767 10658148 10787987) (quad 10918425 11049289 11180611 11312480)) (n (quad 11444774 11577527 11710774 11844446) (quad 11978577 12113150 12248148 12383554)))) (n (n (n (quad 12519352 12655526 12792060 12928939) (quad 13066148 13203672 13341497 13479609)) (n (quad 13617994 13756639 13895531 14034657) (quad 14174005 14313563 14453319 14593262))) (n (n (quad 14733381 14873665 15014104 15154688) (quad 15295407 15436252 15577214 15718284)) (n (quad 15859454 16000716 16142062 16283485) (quad 16424978 16566534 16708147 16849811))))) (n (n (n (n (quad 16991520 17133269 17275053 17416867) (quad 17558707 17700569 17842449 17984344)) (n (quad 18126251 18268167 18410090 18552018) (quad 18693949 18835882 18977816 19119750))) (quadraticTree 4 19261684 141934 0)) (quadraticTree 5 21532628 141934 0)))) (quadraticTree 8 26074516 141934 0)) (quadraticTree 9 62409620 141934 0))
def tailRank_103_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131498 141243 151517)) (n (quad 162338 173723 185690 198256) (quad 211439 225256 239725 254863))))) (n (n (n (n (quad 270688 287217 304468 322458) (quad 341205 360726 381039 402161)) (n (quad 424110 446903 470558 495092) (quad 520523 546868 574145 602371))) (n (n (quad 631564 661741 692920 725118) (quad 758353 792642 828003 864453)) (n (quad 902010 940691 980514 1021496) (quad 1063655 1107008 1151573 1197367)))) (n (n (n (quad 1244408 1292713 1342300 1393186) (quad 1445389 1498926 1553815 1610073)) (n (quad 1667718 1726767 1787238 1849148) (quad 1912515 1977356 2043689 2111531))) (n (n (quad 2180900 2251813 2324288 2398342) (quad 2473993 2551258 2630155 2710701)) (n (quad 2792914 2876811 2962410 3049728) (quad 3138783 3229592 3322173 3416543)))))) (n (n (n (n (n (quad 3512720 3610721 3710564 3812266) (quad 3915845 4021318 4128703 4238017)) (n (quad 4349278 4462503 4577710 4694916) (quad 4814139 4935396 5058705 5184083))) (n (n (quad 5311548 5441117 5572808 5706638) (quad 5842625 5980786 6121139 6263701)) (n (quad 6408490 6555523 6704818 6856392) (quad 7010263 7166448 7324964 7485828)))) (n (n (n (quad 7649056 7814664 7982668 8153083) (quad 8325924 8501206 8678943 8859149)) (n (quad 9041838 9227023 9414717 9604933) (quad 9797683 9992979 10190833 10391256))) (n (n (quad 10594259 10799853 11008048 11218854) (quad 11432281 11648338 11867034 12088378)) (n (quad 12312378 12539042 12768378 13000393) (quad 13235094 13472488 13712581 13955379))))) (n (n (n (n (quad 14200888 14449113 14700059 14953731) (quad 15210133 15469269 15731143 15995758)) (n (quad 16263117 16533223 16806078 17081684) (quad 17360043 17641156 17925024 18211648))) (quadraticTree 4 18501028 292136 2756)) (quadraticTree 5 23505924 336232 2756)))) (quadraticTree 8 35632324 424424 2756)) (quadraticTree 9 234240708 1129960 2756))
theorem rank_eq_103_52 : buildWUTables 103 52 = (baseRank_103_52, tailRank_103_52) := by
  decide +kernel
private theorem baseStats_103_52 : tailBase 103 52 = (141934, 10260588, 8456786, 802879298) := by decide +kernel
private theorem plateStats_103_52 : tailPlate 103 52 = (2756, 188786) := by decide +kernel
theorem groupStats_278_103_52 : statsWU 278 103 52 = (626990, 102663756, 41683122, 19657733602) :=
  statsWU_of_cached (by decide) baseStats_103_52 plateStats_103_52 (by decide +kernel)
theorem groupStats_279_103_52 : statsWU 279 103 52 = (629746, 103432680, 41871908, 19872263398) :=
  statsWU_of_cached (by decide) baseStats_103_52 plateStats_103_52 (by decide +kernel)

def baseRank_142_71 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 5183 10436 15758) (quad 26259 36897 47670 63615)) (n (quad 79761 96105 117611 139379) (quad 161405 188580 216075 243885))) (n (n (quad 276828 310146 343833 382634) (quad 421862 461510 506250 551466)) (n (quad 597150 647901 699174 750960) (quad 807785 865175 923120 986073)))) (n (n (n (quad 1049631 1113783 1182909 1252677) (quad 1323075 1398410 1474421 1551095)) (n (quad 1632666 1714944 1797915 1885740) (quad 1974300 2063580 2157668 2252516))) (n (n (quad 2348108 2448459 2549592 2651490) (quad 2758095 2865501 2973690 3086531)) (n (quad 3200189 3314645 3433695 3553575) (quad 3674265 3799488 3925551 4052433))))) (n (n (n (n (quad 4183784 4315982 4449005 4586430) (quad 4724706 4863810 5007246 5151534)) (n (quad 5296650 5446026 5596254 5747310) (quad 5902554 6058650 6215574 6376614))) (n (n (quad 6538506 6701226 6867990 7035606) (quad 7204050 7376466 7549734 7723830)) (n (quad 7901826 8080674 8260350 8443854) (quad 8628210 8813394 9002334 9192126)))) (n (n (n (quad 9382746 9577050 9772206 9968190) (quad 10167786 10368234 10569510 10774326)) (n (quad 10979994 11186490 11396454 11607270) (quad 11818914 12033954 12249846 12466566))) (n (n (quad 12686610 12907506 13129230 13354206) (quad 13580034 13806690 14036526 14267214)) (n (quad 14498730 14733354 14968830 15205134) (quad 15444474 15684666 15925686 16169670)))))) (n (n (n (n (n (quad 16414506 16660170 16908726 17158134) (quad 17408370 17661426 17915334 18170070)) (n (quad 18427554 18685890 18945054 19206894) (quad 19469586 19733106 19999230 20266206))) (n (n (quad 20534010 20804346 21075534 21347550) (quad 21622026 21897354 22173510 22452054)) (n (quad 22731450 23011674 23294214 23577606) (quad 23861826 24148290 24435606 24723750)))) (n (n (n (quad 25014066 25305234 25597230 25891326) (quad 26186274 26482050 26779854 27078510)) (n (quad 27377994 27679434 27981726 28284846) (quad 28589850 28895706 29202390 29510886))) (n (n (quad 29820234 30130410 30442326 30755094) (quad 31068690 31383954 31700070 32017014)) (n (quad 32335554 32654946 32975166 33296910) (quad 33619506 33942930 34267806 34593534))))) (n (n (n (n (quad 34920090 35248026 35576814 35906430) (quad 36237354 36569130 36901734 37235574)) (n (quad 37570266 37905786 38242470 38580006) (quad 38918370 39257826 39598134 39939270))) (n (n (quad 40281426 40624434 40968270 41313054) (quad 41658690 42005154 42352494 42700686)) (n (quad 43049706 43399531 43750138 44101504) (quad 44453607 44806425 45159936 45514119)))) (n (n (n (quad 45868953 46224417 46580491 46937155) (quad 47294389 47652174 48010491 48369321)) (n (quad 48728646 49088448 49448709 49809412) (quad 50170540 50532076 50894004 51256308))) (n (n (quad 51618972 51981981 52345320 52708974) (quad 53072929 53437171 53801686 54166461)) (n (quad 54531483 54896739 55262217 55627905) (quad 55993791 56359864 56726113 57092527))))))) (n (n (n (n (n (n (quad 57459096 57825810 58192659 58559634) (quad 58926726 59293926 59661226 60028618)) (n (quad 60396094 60763647 61131270 61498956) (quad 61866699 62234493 62602332 62970211))) (n (n (quad 63338125 63706069 64074039 64442031) (quad 64810041 65178066 65546103 65914149)) (n (quad 66282202 66650260 67018321 67386384) (quad 67754448 68122512 68490576 68858640)))) (quadraticTree 5 69226704 368064 0)) (quadraticTree 6 81004752 368064 0)) (quadraticTree 7 104560848 368064 0))) (quadraticTree 9 151673040 368064 0))
def tailRank_142_71 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287914 305371 323610) (quad 342654 362526 383250 404850)) (n (quad 427350 450774 475146 500490) (quad 526830 554190 582594 612066))) (n (n (quad 642630 674310 707130 741114) (quad 776286 812670 850290 889170)) (n (quad 929334 970806 1013610 1057770) (quad 1103310 1150254 1198626 1248450)))) (n (n (n (quad 1299750 1352550 1406874 1462746) (quad 1520190 1579230 1639890 1702194)) (n (quad 1766166 1831830 1899210 1968330) (quad 2039214 2111886 2186370 2262690))) (n (n (quad 2340870 2420934 2502906 2586810) (quad 2672670 2760510 2850354 2942226)) (n (quad 3036150 3132150 3230250 3330474) (quad 3432846 3537390 3644130 3753090)))))) (n (n (n (n (n (quad 3864294 3977766 4093530 4211610) (quad 4332030 4454814 4579986 4707570)) (n (quad 4837590 4970070 5105034 5242506) (quad 5382510 5525070 5670210 5817954))) (n (n (quad 5968326 6121350 6277050 6435450) (quad 6596574 6760446 6927090 7096530)) (n (quad 7268790 7443894 7621866 7802730) (quad 7986510 8173230 8362914 8555586)))) (n (n (n (quad 8751270 8949990 9151770 9356634) (quad 9564606 9775710 9989970 10207410)) (n (quad 10428054 10651926 10879050 11109450) (quad 11343150 11580174 11820546 12064290))) (n (n (quad 12311430 12561990 12815994 13073466) (quad 13334430 13598910 13866930 14138514)) (n (quad 14413686 14692470 14974890 15260970) (quad 15550734 15844206 16141410 16442370))))) (n (n (n (n (quad 16747110 17055654 17368026 17684250) (quad 18004350 18328350 18656274 18988146)) (n (quad 19323990 19663830 20007690 20355594) (quad 20707566 21063630 21423810 21788130))) (n (n (quad 22156614 22529286 22906170 23287290) (quad 23672670 24062334 24456306 24854610)) (n (quad 25257270 25664309 26075750 26491616) (quad 26911929 27336711 27765984 28199769)))) (n (n (n (quad 28638087 29080959 29528405 29980445) (quad 30437099 30898386 31364325 31834935)) (n (quad 32310234 32790240 33274971 33764444) (quad 34258676 34757684 35261484 35770092))) (n (n (quad 36283524 36801795 37324920 37852914) (quad 38385791 38923565 39466250 40013859)) (n (quad 40566405 41123901 41686359 42253791) (quad 42826209 43403624 43986047 44573489))))))) (n (n (n (n (n (n (quad 45165960 45763470 46366029 46973646) (quad 47586330 48204090 48826934 49454870)) (n (quad 50087906 50726049 51369306 52017684) (quad 52671189 53329827 53993604 54662525))) (n (n (quad 55336595 56015819 56700201 57389745) (quad 58084455 58784334 59489385 60199611)) (n (quad 60915014 61635596 62361359 63092304) (quad 63828432 64569744 65316240 66067920)))) (quadraticTree 5 66824784 762048 5184)) (quadraticTree 6 93781584 927936 5184)) (quadraticTree 7 163620432 1259712 5184))) (quadraticTree 9 366999120 1923264 5184))
theorem rank_eq_142_71 : buildWUTables 142 71 = (baseRank_142_71, tailRank_142_71) := by
  decide +kernel
private theorem baseStats_142_71 : tailBase 142 71 = (368064, 36775728, 30304788, 3974447088) := by decide +kernel
private theorem plateStats_142_71 : tailPlate 142 71 = (5184, 489900) := by decide +kernel
theorem groupStats_466_142_71 : statsWU 466 142 71 = (2052864, 548954928, 189522288, 174506533488) :=
  statsWU_of_cached (by decide) baseStats_142_71 plateStats_142_71 (by decide +kernel)

end Koala7000.Anchor25QCert
