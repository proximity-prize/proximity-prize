import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_47_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 599 1220 1863) (quad 3101 4380 5700 7608)) (n (quad 9573 11595 14195 16865) (quad 19605 22910 26295 29760))) (n (n (quad 33774 37875 42063 46781) (quad 51590 56490 61898 67398)) (n (quad 72990 79066 85233 91493) (quad 98212 105022 111925 119263)))) (n (n (n (quad 126691 134213 142145 150167) (quad 158283 166785 175376 184062)) (n (quad 193109 202245 211476 221044) (quad 230700 240452 250516 260668))) (n (n (quad 270916 281452 292075 302795) (quad 313778 324848 336015 347421)) (n (quad 358913 370503 382307 394197) (quad 406185 418363 430626 442988))))) (n (n (n (n (quad 455515 468127 480838 493690) (quad 506626 519662 532814 546050)) (n (quad 559386 572814 586326 599915) (quad 613574 627296 641075 654905))) (n (n (quad 668780 682695 696645 710625) (quad 724631 738659 752705 766766)) (n (quad 780839 794921 809010 823104) (quad 837201 851300 865400 879500)))) (quadraticTree 5 893600 14100 0))) (quadraticTree 7 1344800 14100 0)) (quadraticTree 8 3149600 14100 0)) (quadraticTree 9 6759200 14100 0))
def tailRank_47_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7874 9087 10432) (quad 11918 13553 15345 17302)))) (n (n (n (quad 19433 21745 24247 26947) (quad 29853 32973 36316 39889)) (n (quad 43701 47760 52074 56651) (quad 61500 66628 72044 77756))) (n (n (quad 83772 90100 96749 103726) (quad 111040 118699 126711 135084)) (n (quad 143827 152947 162453 172353) (quad 182655 193367 204498 216055))))) (n (n (n (n (quad 228047 240482 253368 266713) (quad 280526 294814 309586 324850)) (n (quad 340614 356886 373674 390985) (quad 408826 427204 446125 465595))) (n (n (quad 485620 506205 527355 549075) (quad 571369 594241 617695 641734)) (n (quad 666361 691579 717390 743796) (quad 770799 798400 826600 855400)))) (quadraticTree 5 884800 30000 600))) (quadraticTree 7 2142400 49200 600)) (quadraticTree 8 13316800 126000 600)) (quadraticTree 9 65156800 279600 600))
theorem rank_eq_47_25 : buildWUTables 47 25 = (baseRank_47_25, tailRank_47_25) := by
  decide +kernel
private theorem baseStats_47_25 : tailBase 47 25 = (14100, 460000, 379500, 16295500) := by decide +kernel
private theorem plateStats_47_25 : tailPlate 47 25 = (600, 18700) := by decide +kernel
theorem groupStats_185_47_25 : statsWU 185 47 25 = (97500, 10134400, 2978800, 1272799900) :=
  statsWU_of_cached (by decide) baseStats_47_25 plateStats_47_25 (by decide +kernel)
theorem groupStats_186_47_25 : statsWU 186 47 25 = (98100, 10246000, 2997500, 1293557500) :=
  statsWU_of_cached (by decide) baseStats_47_25 plateStats_47_25 (by decide +kernel)
theorem groupStats_187_47_25 : statsWU 187 47 25 = (98700, 10358200, 3016200, 1314538900) :=
  statsWU_of_cached (by decide) baseStats_47_25 plateStats_47_25 (by decide +kernel)
theorem groupStats_188_47_25 : statsWU 188 47 25 = (99300, 10471000, 3034900, 1335745300) :=
  statsWU_of_cached (by decide) baseStats_47_25 plateStats_47_25 (by decide +kernel)
theorem groupStats_189_47_25 : statsWU 189 47 25 = (99900, 10584400, 3053600, 1357177900) :=
  statsWU_of_cached (by decide) baseStats_47_25 plateStats_47_25 (by decide +kernel)
theorem groupStats_190_47_25 : statsWU 190 47 25 = (100500, 10698400, 3072300, 1378837900) :=
  statsWU_of_cached (by decide) baseStats_47_25 plateStats_47_25 (by decide +kernel)

def baseRank_65_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1115 2259 3436) (quad 5720 8063 10466 13968)) (n (quad 17554 21226 25985 30851) (quad 35826 41873 48047 54350))) (n (n (quad 61707 69208 76855 85535) (quad 94373 103371 113378 123554)) (n (quad 133901 145230 156736 168421) (quad 181058 193877 206880 220802)))) (n (n (n (quad 234909 249203 264383 279749) (quad 295306 311713 328309 345096)) (n (quad 362700 380491 398477 417242) (quad 436197 455346 475241 495324))) (n (n (quad 515605 536594 557774 579151) (quad 601203 623444 645886 668965)) (n (quad 692236 715707 739782 764047) (quad 788516 813551 838779 864210))))) (n (n (n (n (quad 890174 916329 942691 969548) (quad 996599 1023856 1051575 1079486)) (n (quad 1107607 1136152 1164892 1193841) (quad 1223181 1252714 1282460 1312559))) (n (n (quad 1342854 1373361 1404188 1435209) (quad 1466446 1497965 1529681 1561612)) (n (quad 1593792 1626167 1658761 1691566) (quad 1724569 1757790 1791189 1824785)))) (n (n (n (quad 1858567 1892526 1926650 1960960) (quad 1995415 2030035 2064810 2099730)) (n (quad 2134785 2169966 2205264 2240670) (quad 2276176 2311774 2347456 2383215))) (n (n (quad 2419044 2454936 2490885 2526885) (quad 2562930 2599015 2635135 2671285)) (n (quad 2707461 2743659 2779875 2816106) (quad 2852349 2888601 2924860 2961124)))))) (n (n (n (n (n (quad 2997391 3033660 3069930 3106200) (quad 3142470 3178740 3215010 3251280)) (n (quad 3287550 3323820 3360090 3396360) (quad 3432630 3468900 3505170 3541440))) (quadraticTree 4 3577710 36270 0)) (quadraticTree 5 4158030 36270 0)) (quadraticTree 6 5318670 36270 0))) (quadraticTree 8 7639950 36270 0)) (quadraticTree 9 16925070 36270 0))
def tailRank_65_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19568 21942 24523 27323) (quad 30351 33620 37139 40921)) (n (quad 44975 49315 53949 58891) (quad 64150 69739 75667 81948))) (n (n (quad 88590 95607 103008 110806) (quad 119010 127634 136686 146180)) (n (quad 156125 166534 177416 188785) (quad 200649 213022 225913 239335))))) (n (n (n (n (quad 253297 267813 282891 298545) (quad 314784 331621 349065 367130)) (n (quad 385824 405161 425150 445804) (quad 467132 489148 511860 535282))) (n (n (quad 559423 584296 609910 636279) (quad 663411 691320 720015 749509)) (n (quad 779811 810935 842889 875687) (quad 909338 943855 979247 1015527)))) (n (n (n (quad 1052704 1090790 1129795 1169730) (quad 1210605 1252431 1295218 1338976)) (n (quad 1383715 1429444 1476172 1523908) (quad 1572660 1622436 1673244 1725091))) (n (n (quad 1777984 1831930 1886935 1943005) (quad 2000146 2058363 2117661 2178045)) (n (quad 2239519 2302087 2365753 2430520) (quad 2496391 2563369 2631456 2700654)))))) (n (n (n (n (n (quad 2770965 2842390 2914930 2988586) (quad 3063358 3139246 3216250 3294370)) (n (quad 3373606 3453958 3535426 3618010) (quad 3701710 3786526 3872458 3959506))) (quadraticTree 4 4047670 89280 1116)) (quadraticTree 5 5610070 107136 1116)) (quadraticTree 6 9591958 142848 1116))) (quadraticTree 8 20984086 214272 1116)) (quadraticTree 9 112263958 499968 1116))
theorem rank_eq_65_30 : buildWUTables 65 30 = (baseRank_65_30, tailRank_65_30) := by
  decide +kernel
private theorem baseStats_65_30 : tailBase 65 30 = (36270, 1645170, 1351910, 80917440) := by decide +kernel
private theorem plateStats_65_30 : tailPlate 65 30 = (1116, 48050) := by decide +kernel
theorem groupStats_141_65_30 : statsWU 141 65 30 = (122202, 10496166, 5051760, 1035020436) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_142_65_30 : statsWU 142 65 30 = (123318, 10654638, 5099810, 1057523460) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_143_65_30 : statsWU 143 65 30 = (124434, 10814226, 5147860, 1080344544) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_144_65_30 : statsWU 144 65 30 = (125550, 10974930, 5195910, 1103485920) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_145_65_30 : statsWU 145 65 30 = (126666, 11136750, 5243960, 1126949820) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_146_65_30 : statsWU 146 65 30 = (127782, 11299686, 5292010, 1150738476) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_147_65_30 : statsWU 147 65 30 = (128898, 11463738, 5340060, 1174854120) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_148_65_30 : statsWU 148 65 30 = (130014, 11628906, 5388110, 1199298984) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_149_65_30 : statsWU 149 65 30 = (131130, 11795190, 5436160, 1224075300) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_153_65_30 : statsWU 153 65 30 = (135594, 12471486, 5628360, 1326539724) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_154_65_30 : statsWU 154 65 30 = (136710, 12643350, 5676410, 1353006780) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_155_65_30 : statsWU 155 65 30 = (137826, 12816330, 5724460, 1379818680) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_156_65_30 : statsWU 156 65 30 = (138942, 12990426, 5772510, 1406977656) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_157_65_30 : statsWU 157 65 30 = (140058, 13165638, 5820560, 1434485940) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_158_65_30 : statsWU 158 65 30 = (141174, 13341966, 5868610, 1462345764) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_159_65_30 : statsWU 159 65 30 = (142290, 13519410, 5916660, 1490559360) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_160_65_30 : statsWU 160 65 30 = (143406, 13697970, 5964710, 1519128960) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_161_65_30 : statsWU 161 65 30 = (144522, 13877646, 6012760, 1548056796) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_162_65_30 : statsWU 162 65 30 = (145638, 14058438, 6060810, 1577345100) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_163_65_30 : statsWU 163 65 30 = (146754, 14240346, 6108860, 1606996104) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_167_65_30 : statsWU 167 65 30 = (151218, 14979138, 6301060, 1729271760) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_168_65_30 : statsWU 168 65 30 = (152334, 15166626, 6349110, 1760769744) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_169_65_30 : statsWU 169 65 30 = (153450, 15355230, 6397160, 1792643820) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_170_65_30 : statsWU 170 65 30 = (154566, 15544950, 6445210, 1824896220) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_171_65_30 : statsWU 171 65 30 = (155682, 15735786, 6493260, 1857529176) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_172_65_30 : statsWU 172 65 30 = (156798, 15927738, 6541310, 1890544920) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_173_65_30 : statsWU 173 65 30 = (157914, 16120806, 6589360, 1923945684) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_174_65_30 : statsWU 174 65 30 = (159030, 16314990, 6637410, 1957733700) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_175_65_30 : statsWU 175 65 30 = (160146, 16510290, 6685460, 1991911200) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_176_65_30 : statsWU 176 65 30 = (161262, 16706706, 6733510, 2026480416) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_177_65_30 : statsWU 177 65 30 = (162378, 16904238, 6781560, 2061443580) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_178_65_30 : statsWU 178 65 30 = (163494, 17102886, 6829610, 2096802924) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_179_65_30 : statsWU 179 65 30 = (164610, 17302650, 6877660, 2132560680) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_180_65_30 : statsWU 180 65 30 = (165726, 17503530, 6925710, 2168719080) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_181_65_30 : statsWU 181 65 30 = (166842, 17705526, 6973760, 2205280356) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_182_65_30 : statsWU 182 65 30 = (167958, 17908638, 7021810, 2242246740) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_183_65_30 : statsWU 183 65 30 = (169074, 18112866, 7069860, 2279620464) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_184_65_30 : statsWU 184 65 30 = (170190, 18318210, 7117910, 2317403760) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_185_65_30 : statsWU 185 65 30 = (171306, 18524670, 7165960, 2355598860) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_187_65_30 : statsWU 187 65 30 = (173538, 18940938, 7262060, 2433233400) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_188_65_30 : statsWU 188 65 30 = (174654, 19150746, 7310110, 2472677304) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_214_65_30 : statsWU 214 65 30 = (203670, 24997470, 8559410, 3652424340) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_233_65_30 : statsWU 233 65 30 = (224874, 29747166, 9472360, 4716992364) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_234_65_30 : statsWU 234 65 30 = (225990, 30008310, 9520410, 4778100060) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_259_65_30 : statsWU 259 65 30 = (253890, 36899610, 10721660, 6481701960) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_260_65_30 : statsWU 260 65 30 = (255006, 37189770, 10769710, 6557143560) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_261_65_30 : statsWU 261 65 30 = (256122, 37481046, 10817760, 6633166596) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_262_65_30 : statsWU 262 65 30 = (257238, 37773438, 10865810, 6709773300) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_263_65_30 : statsWU 263 65 30 = (258354, 38066946, 10913860, 6786965904) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_264_65_30 : statsWU 264 65 30 = (259470, 38361570, 10961910, 6864746640) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_265_65_30 : statsWU 265 65 30 = (260586, 38657310, 11009960, 6943117740) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_266_65_30 : statsWU 266 65 30 = (261702, 38954166, 11058010, 7022081436) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)

def baseRank_66_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1155 2342 3560) (quad 5929 8359 10848 14481)) (n (quad 18201 22005 26943 31991) (quad 37145 43420 49825 56355))) (n (n (quad 63990 71772 79695 88704) (quad 97874 107198 117586 128146)) (n (quad 138870 150633 162576 174690) (quad 187815 201125 214610 229075)))) (n (n (n (quad 243727 258555 274329 290290) (quad 306427 323476 340712 358124)) (n (quad 376414 394891 413544 433041) (quad 452725 472585 493255 514112))) (n (n (quad 535145 556954 578950 601122) (quad 624036 647137 670414 694399)) (n (quad 718571 742919 767941 793150) (quad 818535 844560 870772 897160))))) (n (n (n (n (quad 924154 951335 978692 1006621) (quad 1034737 1063029 1091859 1120876)) (n (quad 1150069 1179766 1209650 1239710) (quad 1270240 1300957 1331850 1363179))) (n (n (quad 1394695 1426387 1458481 1490762) (quad 1523219 1556044 1589056 1622244)) (n (quad 1655766 1689475 1723360 1757545) (quad 1791917 1826465 1861279 1896280)))) (n (n (n (quad 1931457 1966866 2002462 2038234) (quad 2074204 2110361 2146694 2183192)) (n (quad 2219845 2256643 2293576 2330635) (quad 2367811 2405095 2442479 2479955))) (n (n (quad 2517515 2555152 2592859 2630629) (quad 2668456 2706334 2744257 2782220)) (n (quad 2820218 2858246 2896300 2934376) (quad 2972470 3010579 3048700 3086830)))))) (n (n (n (n (n (quad 3124967 3163109 3201254 3239401) (quad 3277549 3315697 3353845 3391993)) (n (quad 3430141 3468289 3506437 3544585) (quad 3582733 3620881 3659029 3697177))) (quadraticTree 4 3735325 38148 0)) (quadraticTree 5 4345693 38148 0)) (quadraticTree 6 5566429 38148 0))) (quadraticTree 8 8007901 38148 0)) (quadraticTree 9 17773789 38148 0))
def tailRank_66_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27338) (quad 30377 33660 37198 41002)) (n (quad 45084 49455 54126 59109) (quad 64415 70055 76041 82384))) (n (n (quad 89095 96186 103668 111552) (quad 119850 128573 137732 147339)) (n (quad 157405 167941 178959 190470) (quad 202485 215016 228074 241670))))) (n (n (n (n (quad 255816 270523 285802 301665) (quad 318123 335187 352869 371180)) (n (quad 390131 409734 430000 450940) (quad 472566 494889 517920 541671))) (n (n (quad 566153 591377 617355 644098) (quad 671617 699924 729030 758946)) (n (quad 789684 821255 853670 886941) (quad 921079 956095 992001 1028808)))) (n (n (n (quad 1066527 1105170 1144748 1185272) (quad 1226754 1269205 1312636 1357058)) (n (quad 1402481 1448915 1496370 1544855) (quad 1594379 1644951 1696579 1749271))) (n (n (quad 1803035 1857878 1913807 1970829) (quad 2028950 2088176 2148513 2209966)) (n (quad 2272540 2336240 2401070 2467034) (quad 2534136 2602379 2671766 2742300)))))) (n (n (n (n (n (quad 2813983 2886817 2960804 3035945) (quad 3112241 3189693 3268301 3348065)) (n (quad 3428985 3511061 3594293 3678681) (quad 3764225 3850925 3938781 4027793))) (quadraticTree 4 4117961 91324 1156)) (quadraticTree 5 5717865 109820 1156)) (quadraticTree 6 9805481 146812 1156))) (quadraticTree 8 21531945 220796 1156)) (quadraticTree 9 115787561 516732 1156))
theorem rank_eq_66_33 : buildWUTables 66 33 = (baseRank_66_33, tailRank_66_33) := by
  decide +kernel
private theorem baseStats_66_33 : tailBase 66 33 = (38148, 1757987, 1449811, 87819875) := by decide +kernel
private theorem plateStats_66_33 : tailPlate 66 33 = (1156, 50677) := by decide +kernel
theorem groupStats_242_66_33 : statsWU 242 66 33 = (242760, 33268235, 10419640, 5474571795) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_243_66_33 : statsWU 243 66 33 = (243916, 33549143, 10470317, 5542832439) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_244_66_33 : statsWU 244 66 33 = (245072, 33831207, 10520994, 5611656055) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_246_66_33 : statsWU 246 66 33 = (247384, 34398803, 10622348, 5751001451) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_247_66_33 : statsWU 247 66 33 = (248540, 34684335, 10673025, 5821527855) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_249_66_33 : statsWU 249 66 33 = (250852, 35258867, 10774379, 5964299635) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_250_66_33 : statsWU 250 66 33 = (252008, 35547867, 10825056, 6036549635) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_251_66_33 : statsWU 251 66 33 = (253164, 35838023, 10875733, 6109378791) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_252_66_33 : statsWU 252 66 33 = (254320, 36129335, 10926410, 6182789415) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_253_66_33 : statsWU 253 66 33 = (255476, 36421803, 10977087, 6256783819) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_254_66_33 : statsWU 254 66 33 = (256632, 36715427, 11027764, 6331364315) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_255_66_33 : statsWU 255 66 33 = (257788, 37010207, 11078441, 6406533215) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_256_66_33 : statsWU 256 66 33 = (258944, 37306143, 11129118, 6482292831) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_257_66_33 : statsWU 257 66 33 = (260100, 37603235, 11179795, 6558645475) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_258_66_33 : statsWU 258 66 33 = (261256, 37901483, 11230472, 6635593459) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_259_66_33 : statsWU 259 66 33 = (262412, 38200887, 11281149, 6713139095) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_260_66_33 : statsWU 260 66 33 = (263568, 38501447, 11331826, 6791284695) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_261_66_33 : statsWU 261 66 33 = (264724, 38803163, 11382503, 6870032571) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_262_66_33 : statsWU 262 66 33 = (265880, 39106035, 11433180, 6949385035) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_263_66_33 : statsWU 263 66 33 = (267036, 39410063, 11483857, 7029344399) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_264_66_33 : statsWU 264 66 33 = (268192, 39715247, 11534534, 7109912975) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)

def baseRank_84_38 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1832 3701 5614) (quad 9348 13160 17051 22755)) (n (quad 28570 34501 42230 50104) (quad 58125 67929 77907 88062))) (n (n (quad 99981 112101 124425 138491) (quad 152782 167301 183537 200019)) (n (quad 216750 235170 253854 272805) (quad 293414 314302 335472 358266)))) (n (n (n (quad 381351 404730 429696 454962) (quad 480531 507647 535069 562800)) (n (quad 592036 621582 651443 682765) (quad 714402 746357 779731 813421))) (n (n (quad 847435 882821 918528 954559) (quad 991920 1029600 1067610 1106900)) (n (quad 1146514 1186456 1227636 1269137) (quad 1310972 1353995 1397344 1441025))))) (n (n (n (n (quad 1485852 1531002 1576490 1623074) (quad 1669986 1717234 1765536 1814163)) (n (quad 1863132 1913105 1963408 2014051) (quad 2065656 2117588 2169866 2223056))) (n (n (quad 2276578 2330444 2385180 2440245) (quad 2495660 2551895 2608464 2665381)) (n (quad 2723076 2781102 2839482 2898590) (quad 2958034 3017830 3078312 3139127)))) (n (n (n (quad 3200300 3262109 3324256 3386759) (quad 3449856 3513288 3577082 3641420)) (n (quad 3706098 3771136 3836676 3902553) (quad 3968796 4035491 4102528 4169929))) (n (n (quad 4237740 4305890 4374410 4443290) (quad 4512514 4582106 4652016 4722268)) (n (quad 4792847 4863742 4934938 5006460) (quad 5078257 5150354 5222737 5295394)))))) (n (n (n (n (n (quad 5368311 5441514 5514951 5588648) (quad 5662592 5736770 5811170 5885780)) (n (quad 5960588 6035583 6110754 6186090) (quad 6261581 6337217 6412988 6488885))) (n (n (quad 6564899 6641021 6717243 6793557) (quad 6869955 6946430 7022975 7099583)) (n (quad 7176248 7252964 7329725 7406526) (quad 7483362 7560228 7637120 7714034)))) (n (n (n (quad 7790966 7867913 7944872 8021840) (quad 8098815 8175795 8252778 8329763)) (n (quad 8406749 8483735 8560721 8637707) (quad 8714693 8791679 8868665 8945651))) (quadraticTree 4 9022637 76986 0))) (quadraticTree 6 10254413 76986 0))) (quadraticTree 8 15181517 76986 0)) (quadraticTree 9 34889933 76986 0))
def tailRank_84_38 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45149 49557 54277 59324) (quad 64710 70450 76556 83044))) (n (n (quad 89925 97216 104928 113078) (quad 121677 130743 140286 150325)) (n (quad 160870 171939 183543 195700) (quad 208420 221722 235616 250120))))) (n (n (n (n (quad 265245 281009 297422 314503) (quad 332262 350717 369879 389766)) (n (quad 410388 431764 453904 476826) (quad 500541 525067 550414 576601))) (n (n (quad 603638 631543 660327 690008) (quad 720596 752110 784560 817964)) (n (quad 852333 887685 924030 961387) (quad 999766 1039185 1079655 1121194)))) (n (n (n (quad 1163812 1207528 1252352 1298302) (quad 1345389 1393631 1443038 1493629)) (n (quad 1545414 1598411 1652631 1708092) (quad 1764804 1822786 1882048 1942608))) (n (n (quad 2004477 2067673 2132206 2198095) (quad 2265350 2333989 2404023 2475469)) (n (quad 2548338 2622647 2698407 2775634) (quad 2854340 2934540 3016246 3099473)))))) (n (n (n (n (n (quad 3184233 3270540 3358407 3447847) (quad 3538873 3631498 3725734 3821593)) (n (quad 3919087 4018227 4119024 4221489) (quad 4325632 4431463 4538992 4648228))) (n (n (quad 4759180 4871857 4986267 5102418) (quad 5220318 5339974 5461393 5584582)) (n (quad 5709547 5836294 5964829 6095157) (quad 6227283 6361212 6496948 6634495)))) (n (n (n (quad 6773857 6915037 7058038 7202863) (quad 7349514 7497993 7648302 7800442)) (n (quad 7954414 8110219 8267857 8427328) (quad 8588632 8751769 8916739 9083542))) (quadraticTree 4 9252178 170469 1833))) (quadraticTree 6 12199642 199797 1833))) (quadraticTree 8 28681978 317109 1833)) (quadraticTree 9 169691002 786357 1833))
theorem rank_eq_84_38 : buildWUTables 84 38 = (baseRank_84_38, tailRank_84_38) := by
  decide +kernel
private theorem baseStats_84_38 : tailBase 84 38 = (76986, 4526899, 3711734, 288404831) := by decide +kernel
private theorem plateStats_84_38 : tailPlate 84 38 = (1833, 101933) := by decide +kernel
theorem groupStats_222_84_38 : statsWU 222 84 38 = (331773, 43509310, 17880421, 6662920784) :=
  statsWU_of_cached (by decide) baseStats_84_38 plateStats_84_38 (by decide +kernel)
theorem groupStats_228_84_38 : statsWU 228 84 38 = (342771, 45989359, 18492019, 7222203911) :=
  statsWU_of_cached (by decide) baseStats_84_38 plateStats_84_38 (by decide +kernel)
theorem groupStats_231_84_38 : statsWU 231 84 38 = (348270, 47254129, 18797818, 7513104677) :=
  statsWU_of_cached (by decide) baseStats_84_38 plateStats_84_38 (by decide +kernel)
theorem groupStats_267_84_38 : statsWU 267 84 38 = (414258, 63718135, 22467406, 11627995379) :=
  statsWU_of_cached (by decide) baseStats_84_38 plateStats_84_38 (by decide +kernel)

def baseRank_85_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1889 3818 5789) (quad 9643 13576 17589 23477)) (n (quad 29480 35598 43580 51710) (quad 59987 70114 80419 90900))) (n (n (quad 103214 115733 128454 142988) (quad 157751 172739 189517 206545)) (n (quad 223818 242855 262160 281727) (quad 303029 324614 346475 370039)))) (n (n (n (quad 393898 418044 443858 469976) (quad 496389 524432 552785 581438)) (n (quad 611680 642235 673092 705495) (quad 738212 771233 805755 840593))) (n (n (quad 875734 912333 949247 986466) (quad 1025097 1064045 1103297 1143918)) (n (quad 1184855 1226098 1268664 1311548) (quad 1354737 1399206 1443992 1489085))))) (n (n (n (n (quad 1535412 1582058 1629010 1677153) (quad 1725614 1774383 1824297 1874531)) (n (quad 1925072 1976715 2028677 2080948) (quad 2134275 2187923 2241879 2296848))) (n (n (quad 2352137 2407736 2464302 2521190) (quad 2578387 2636508 2694950 2753703)) (n (quad 2813334 2873288 2933552 2994651) (quad 3056072 3117805 3180327 3243173)))) (n (n (n (quad 3306330 3370233 3434459 3498998) (quad 3564237 3629801 3695677 3762210)) (n (quad 3829067 3896238 3964020 4032128) (quad 4100549 4169538 4238852 4308481))) (n (n (quad 4378632 4449110 4519902 4591173) (quad 4662770 4734683 4807029 4879703)) (n (quad 4952692 5026071 5099777 5173800) (quad 5248167 5322863 5397875 5473188)))))) (n (n (n (n (n (quad 5548830 5624745 5700961 5777464) (quad 5854240 5931276 6008559 6086076)) (n (quad 6163815 6241764 6319911 6398245) (quad 6476755 6555430 6634260 6713235))) (n (n (quad 6792345 6871581 6950934 7030395) (quad 7109956 7189609 7269346 7349160)) (n (quad 7429044 7508991 7588995 7669050) (quad 7749150 7829290 7909465 7989670)))) (n (n (n (quad 8069901 8150154 8230425 8310711) (quad 8391009 8471316 8551630 8631949)) (n (quad 8712271 8792595 8872920 8953245) (quad 9033570 9113895 9194220 9274545))) (quadraticTree 4 9354870 80325 0))) (quadraticTree 6 10640070 80325 0))) (quadraticTree 8 15780870 80325 0)) (quadraticTree 9 36344070 80325 0))
def tailRank_85_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64737 70492 76620 83134))) (n (n (quad 90050 97381 105143 113349) (quad 122015 131154 140782 150912)) (n (quad 161560 172739 184465 196751) (quad 209613 223064 237120 251794))))) (n (n (n (n (quad 267102 283057 299675 316969) (quad 334955 353646 373058 393204)) (n (quad 414100 435759 458197 481427) (quad 505465 530324 556020 582566))) (n (n (quad 609978 638269 667455 697549) (quad 728567 760522 793430 827304)) (n (quad 862160 898011 934873 972759) (quad 1011685 1051664 1092712 1134842)))) (n (n (n (quad 1178070 1222409 1267875 1314481) (quad 1362243 1411174 1461290 1512604)) (n (quad 1565132 1618887 1673885 1730139) (quad 1787665 1846476 1906588 1968014))) (n (n (quad 2030770 2094869 2160327 2227157) (quad 2295375 2364994 2436030 2508496)) (n (quad 2582408 2657779 2734625 2812959) (quad 2892797 2974152 3057040 3141474)))))) (n (n (n (n (n (quad 3227469 3315039 3404198 3494960) (quad 3587339 3681348 3777000 3874308)) (n (quad 3973284 4073940 4176288 4280339) (quad 4386104 4493594 4602819 4713789))) (n (n (quad 4826514 4941003 5057265 5175309) (quad 5295143 5416775 5540213 5665464)) (n (quad 5792535 5921433 6052164 6184734) (quad 6319149 6455414 6593534 6733514)))) (n (n (n (quad 6875358 7019070 7164654 7312113) (quad 7461450 7612668 7765769 7920755)) (n (quad 8077628 8236389 8397039 8559579) (quad 8724009 8890329 9058539 9228639))) (quadraticTree 4 9400629 173880 1890))) (quadraticTree 6 12409509 204120 1890))) (quadraticTree 8 29283429 325080 1890)) (quadraticTree 9 174193509 808920 1890))
theorem rank_eq_85_41 : buildWUTables 85 41 = (baseRank_85_41, tailRank_85_41) := by
  decide +kernel
private theorem baseStats_85_41 : tailBase 85 41 = (80325, 4782330, 3939530, 308378070) := by decide +kernel
private theorem plateStats_85_41 : tailPlate 85 41 = (1890, 106729) := by decide +kernel
theorem groupStats_251_85_41 : statsWU 251 85 41 = (395955, 57808170, 21763273, 9950243310) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_252_85_41 : statsWU 252 85 41 = (397845, 58284450, 21870002, 10070265870) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_253_85_41 : statsWU 253 85 41 = (399735, 58762620, 21976731, 10191242880) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_254_85_41 : statsWU 254 85 41 = (401625, 59242680, 22083460, 10313178120) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_255_85_41 : statsWU 255 85 41 = (403515, 59724630, 22190189, 10436075370) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_256_85_41 : statsWU 256 85 41 = (405405, 60208470, 22296918, 10559938410) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_257_85_41 : statsWU 257 85 41 = (407295, 60694200, 22403647, 10684771020) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_269_85_41 : statsWU 269 85 41 = (429975, 66670380, 23684395, 12259764720) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_270_85_41 : statsWU 270 85 41 = (431865, 67180680, 23791124, 12397545720) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_271_85_41 : statsWU 271 85 41 = (433755, 67692870, 23897853, 12536349210) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_272_85_41 : statsWU 272 85 41 = (435645, 68206950, 24004582, 12676178970) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_273_85_41 : statsWU 273 85 41 = (437535, 68722920, 24111311, 12817038780) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_274_85_41 : statsWU 274 85 41 = (439425, 69240780, 24218040, 12958932420) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_275_85_41 : statsWU 275 85 41 = (441315, 69760530, 24324769, 13101863670) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_276_85_41 : statsWU 276 85 41 = (443205, 70282170, 24431498, 13245836310) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_277_85_41 : statsWU 277 85 41 = (445095, 70805700, 24538227, 13390854120) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_278_85_41 : statsWU 278 85 41 = (446985, 71331120, 24644956, 13536920880) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_279_85_41 : statsWU 279 85 41 = (448875, 71858430, 24751685, 13684040370) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_280_85_41 : statsWU 280 85 41 = (450765, 72387630, 24858414, 13832216370) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_281_85_41 : statsWU 281 85 41 = (452655, 72918720, 24965143, 13981452660) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_283_85_41 : statsWU 283 85 41 = (456435, 73986570, 25178601, 14283121230) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_284_85_41 : statsWU 284 85 41 = (458325, 74523330, 25285330, 14435561070) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_285_85_41 : statsWU 285 85 41 = (460215, 75061980, 25392059, 14589076320) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_286_85_41 : statsWU 286 85 41 = (462105, 75602520, 25498788, 14743670760) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_287_85_41 : statsWU 287 85 41 = (463995, 76144950, 25605517, 14899348170) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_289_85_41 : statsWU 289 85 41 = (467775, 77235480, 25818975, 15213967020) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_290_85_41 : statsWU 290 85 41 = (469665, 77783580, 25925704, 15372916020) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_291_85_41 : statsWU 291 85 41 = (471555, 78333570, 26032433, 15532963110) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_292_85_41 : statsWU 292 85 41 = (473445, 78885450, 26139162, 15694112070) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_293_85_41 : statsWU 293 85 41 = (475335, 79439220, 26245891, 15856366680) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_294_85_41 : statsWU 294 85 41 = (477225, 79994880, 26352620, 16019730720) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)

def baseRank_86_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1935 3912 5930) (quad 9879 13909 18018 24051)) (n (quad 30201 36465 44643 52971) (quad 61445 71820 82375 93105))) (n (n (quad 105720 118542 131565 146454) (quad 161574 176918 194106 211546)) (n (quad 229230 248733 268506 288540) (quad 310365 332475 354860 379005)))) (n (n (n (quad 403447 428175 454629 481389) (quad 508443 537186 566241 595595)) (n (quad 626598 657916 689535 722760) (quad 756300 790141 825544 861262))) (n (n (quad 897281 934818 972670 1010823) (quad 1050450 1090392 1130635 1172308)) (n (quad 1214296 1256585 1300260 1344250) (quad 1388541 1434174 1480122 1526371))))) (n (n (n (n (quad 1573918 1621780 1669943 1719360) (quad 1769092 1819125 1870368 1921926)) (n (quad 1973785 2026810 2080150 2133791) (quad 2188554 2243632 2299011 2355468))) (n (n (quad 2412240 2469313 2527420 2585842) (quad 2644565 2704278 2764306 2824635)) (n (quad 2885910 2947500 3009391 3072184) (quad 3135292 3198701 3262968 3327550)))) (n (n (n (quad 3392433 3458130 3524142 3590455) (quad 3657538 3724936 3792635 3861060)) (n (quad 3929800 3998841 4068564 4138602) (quad 4208941 4279918 4351210 4422803))) (n (n (quad 4494990 4567492 4640295 4713648) (quad 4787316 4861285 4935760 5010550)) (n (quad 5085641 5161194 5237062 5313231) (quad 5389818 5466720 5543923 5621500)))))) (n (n (n (n (n (quad 5699392 5777585 5856108 5934946) (quad 6014085 6093511 6173210 6253169)) (n (quad 6333375 6413815 6494477 6575349) (quad 6656419 6737676 6819109 6900707))) (n (n (quad 6982460 7064358 7146391 7228550) (quad 7310826 7393210 7475694 7558270)) (n (quad 7640930 7723667 7806474 7889344) (quad 7972271 8055249 8138272 8221335)))) (n (n (n (quad 8304433 8387561 8470715 8553891) (quad 8637085 8720294 8803515 8886745)) (n (quad 8969982 9053224 9136469 9219716) (quad 9302964 9386212 9469460 9552708))) (quadraticTree 4 9635956 83248 0))) (quadraticTree 6 10967924 83248 0))) (quadraticTree 8 16295796 83248 0)) (quadraticTree 9 37607284 83248 0))
def tailRank_86_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70499 76632 83154))) (n (n (quad 90079 97422 105198 113421) (quad 122106 131268 140921 151080)) (n (quad 161760 172975 184740 197070) (quad 209979 223482 237594 252329))))) (n (n (n (n (quad 267702 283728 300421 317796) (quad 335868 354651 374160 394410)) (n (quad 415415 437190 459750 483109) (quad 507282 532284 558129 584832))) (n (n (quad 612408 640871 670236 700518) (quad 731731 763890 797010 831105)) (n (quad 866190 902280 939389 977532) (quad 1016724 1056979 1098312 1140738)))) (n (n (n (quad 1184271 1228926 1274718 1321661) (quad 1369770 1419060 1469545 1521240)) (n (quad 1574160 1628319 1683732 1740414) (quad 1798379 1857642 1918218 1980121))) (n (n (quad 2043366 2107968 2173941 2241300) (quad 2310060 2380235 2451840 2524890)) (n (quad 2599399 2675382 2752854 2831829) (quad 2912322 2994348 3077921 3163056)))))) (n (n (n (n (n (quad 3249768 3338071 3427980 3519510) (quad 3612675 3707489 3803966 3902119)) (n (quad 4001961 4103505 4206763 4311747) (quad 4418469 4526940 4637171 4749173))) (n (n (quad 4862956 4978530 5095905 5215090) (quad 5336094 5458926 5583594 5710106)) (n (quad 5838470 5968693 6100782 6234744) (quad 6370585 6508311 6647928 6789441)))) (n (n (n (quad 6932855 7078175 7225405 7374549) (quad 7525611 7678594 7833501 7990335)) (n (quad 8149098 8309792 8472419 8636980) (quad 8803476 8971908 9142276 9314580))) (quadraticTree 4 9488820 176176 1936))) (quadraticTree 6 12539956 207152 1936))) (quadraticTree 8 29700660 331056 1936)) (quadraticTree 9 177642036 826672 1936))
theorem rank_eq_86_44 : buildWUTables 86 44 = (baseRank_86_44, tailRank_86_44) := by
  decide +kernel
private theorem baseStats_86_44 : tailBase 86 44 = (83248, 5015692, 4134966, 327268700) := by decide +kernel
private theorem plateStats_86_44 : tailPlate 86 44 = (1936, 110682) := by decide +kernel
theorem groupStats_269_86_44 : statsWU 269 86 44 = (439472, 68245452, 24500454, 12555548060) :=
  statsWU_of_cached (by decide) baseStats_86_44 plateStats_86_44 (by decide +kernel)
theorem groupStats_270_86_44 : statsWU 270 86 44 = (441408, 68768172, 24611136, 12696682460) :=
  statsWU_of_cached (by decide) baseStats_86_44 plateStats_86_44 (by decide +kernel)
theorem groupStats_271_86_44 : statsWU 271 86 44 = (443344, 69292828, 24721818, 12838864236) :=
  statsWU_of_cached (by decide) baseStats_86_44 plateStats_86_44 (by decide +kernel)
theorem groupStats_272_86_44 : statsWU 272 86 44 = (445280, 69819420, 24832500, 12982097260) :=
  statsWU_of_cached (by decide) baseStats_86_44 plateStats_86_44 (by decide +kernel)
theorem groupStats_273_86_44 : statsWU 273 86 44 = (447216, 70347948, 24943182, 13126385404) :=
  statsWU_of_cached (by decide) baseStats_86_44 plateStats_86_44 (by decide +kernel)
theorem groupStats_274_86_44 : statsWU 274 86 44 = (449152, 70878412, 25053864, 13271732540) :=
  statsWU_of_cached (by decide) baseStats_86_44 plateStats_86_44 (by decide +kernel)
theorem groupStats_275_86_44 : statsWU 275 86 44 = (451088, 71410812, 25164546, 13418142540) :=
  statsWU_of_cached (by decide) baseStats_86_44 plateStats_86_44 (by decide +kernel)

def baseRank_104_49 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2799 5646 8546) (quad 14236 20024 25911 34580)) (n (quad 43391 52347 64072 75982) (quad 88079 102930 118006 133308))) (n (n (quad 151346 169646 188208 209485) (quad 231058 252926 277485 302371)) (n (quad 327582 355457 383687 412269) (quad 443485 475081 507053 541626)))) (n (n (n (quad 576601 611973 649910 688268) (quad 727041 768340 810076 852242)) (n (quad 896892 941992 987534 1035515) (quad 1083956 1132848 1184131 1235881))) (n (n (quad 1288088 1342635 1397653 1453132) (quad 1510898 1569139 1627843 1688782)) (n (quad 1750197 1812079 1876140 1940681) (quad 2005688 2072822 2140434 2208516))))) (n (n (n (n (quad 2278667 2349300 2420401 2493519) (quad 2567117 2641187 2717216 2793729)) (n (quad 2870712 2949602 3028974 3108820) (quad 3190515 3272696 3355349 3439799))) (n (n (quad 3524733 3610143 3697292 3784929) (quad 3873040 3962838 4053122 4143884)) (n (quad 4236275 4329156 4422513 4517447) (quad 4612869 4708771 4806192 4904105)))) (n (n (n (quad 5002496 5102354 5202702 5303532) (quad 5405771 5508504 5611717 5716287)) (n (quad 5821349 5926895 6033740 6141081) (quad 6248904 6357974 6467538 6577588))) (n (n (quad 6688827 6800564 6912785 7026143) (quad 7139997 7254339 7369760 7485681)) (n (quad 7602088 7719522 7837454 7955876) (quad 8075267 8195160 8315541 8436839)))))) (n (n (n (n (n (quad 8558637 8680927 8804076 8927729) (quad 9051872 9176822 9302274 9428220)) (n (quad 9554915 9682116 9809809 9938199) (quad 10067093 10196483 10326512 10457049))) (n (n (quad 10588080 10719698 10851822 10984444) (quad 11117595 11251256 11385413 11520047)) (n (quad 11655190 11790777 11926840 12063361) (quad 12200325 12337714 12475561 12613800)))) (n (n (n (quad 12752464 12891536 13031000 13170840) (quad 13311040 13451585 13592460 13733650)) (n (quad 13875141 14016919 14158970 14301281) (quad 14443839 14586631 14729645 14872869))) (n (n (quad 15016291 15159900 15303685 15447635) (quad 15591740 15735990 15880375 16024886)) (n (quad 16169514 16314250 16459086 16604014) (quad 16749026 16894115 17039274 17184496))))) (n (n (n (n (quad 17329775 17475105 17620480 17765895) (quad 17911345 18056825 18202331 18347859)) (n (quad 18493405 18638966 18784539 18930121) (quad 19075710 19221304 19366901 19512500))) (quadraticTree 4 19658100 145600 0)) (quadraticTree 5 21987700 145600 0)))) (quadraticTree 8 26646900 145600 0)) (quadraticTree 9 63920500 145600 0))
def tailRank_104_49 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113525) (quad 122262 131491 141230 151495)) (n (quad 162305 173675 185625 198170) (quad 211330 225120 239561 254667))))) (n (n (n (n (quad 270459 286952 304166 322116) (quad 340823 360301 380571 401648)) (n (quad 423552 446298 469907 494393) (quad 519777 546074 573304 601482))) (n (n (quad 630629 660759 691893 724046) (quad 757238 791484 826805 863215)) (n (quad 900735 939380 979170 1020120) (quad 1062251 1105577 1150119 1195892)))) (n (n (n (quad 1242916 1291206 1340783 1391661) (quad 1443861 1497398 1552292 1608558)) (n (quad 1666217 1725283 1785777 1847714) (quad 1911114 1975992 2042369 2110259))) (n (n (quad 2179683 2250656 2323198 2397324) (quad 2473055 2550405 2629395 2710040)) (n (quad 2792360 2876370 2962091 3049537) (quad 3138729 3229682 3322416 3416946)))))) (n (n (n (n (n (quad 3513293 3611471 3711501 3813398) (quad 3917182 4022868 4130477 4240023)) (n (quad 4351527 4465004 4580474 4697952) (quad 4817459 4939009 5062623 5188316))) (n (n (quad 5316108 5446014 5578055 5712245) (quad 5848605 5987150 6127900 6270870)) (n (quad 6416080 6563545 6713284 6865313) (quad 7019650 7176311 7335314 7496675)))) (n (n (n (quad 7660411 7826539 7995075 8166035) (quad 8339435 8515290 8693615 8874425)) (n (quad 9057734 9243556 9431905 9622794) (quad 9816236 10012244 10210830 10412006))) (n (n (quad 10615784 10822175 11031190 11242840) (quad 11457135 11674085 11893700 12115989)) (n (quad 12340961 12568625 12798989 13032061) (quad 13267849 13506360 13747601 13991579))))) (n (n (n (n (quad 14238300 14487770 14739995 14994980) (quad 15252730 15513250 15776544 16042616)) (n (quad 16311470 16583109 16857536 17134754) (quad 17414765 17697571 17983174 18271575))) (quadraticTree 4 18562775 294000 2800)) (quadraticTree 5 23602775 338800 2800)))) (quadraticTree 8 35833175 428400 2800)) (quadraticTree 9 236895575 1145200 2800))
theorem rank_eq_104_49 : buildWUTables 104 49 = (baseRank_104_49, tailRank_104_49) := by
  decide +kernel
private theorem baseStats_104_49 : tailBase 104 49 = (145600, 10626700, 8740900, 839604500) := by decide +kernel
private theorem plateStats_104_49 : tailPlate 104 49 = (2800, 193375) := by decide +kernel
theorem groupStats_278_104_49 : statsWU 278 104 49 = (635600, 104216700, 42581525, 19965774500) :=
  statsWU_of_cached (by decide) baseStats_104_49 plateStats_104_49 (by decide +kernel)

def baseRank_105_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2861 5773 8736) (quad 14556 20475 26493 35361)) (n (quad 44373 53529 65525 77707) (quad 90075 105270 120690 136335))) (n (n (quad 154791 173508 192486 214256) (quad 236320 258678 283806 309258)) (n (quad 335034 363555 392427 421650) (quad 453590 485905 518595 553971)))) (n (n (n (quad 589743 625911 664731 703965) (quad 743613 785876 828568 871689)) (n (quad 917385 963522 1010100 1059210) (quad 1108770 1158780 1211276 1264228))) (n (n (quad 1317636 1373481 1429785 1486548) (quad 1545696 1605303 1665370 1727768)) (n (quad 1790625 1853942 1919537 1985590) (quad 2052104 2120842 2190038 2259695))))) (n (n (n (n (quad 2331523 2403808 2476555 2551419) (quad 2626740 2702523 2780370 2858673)) (n (quad 2937439 3018215 3099447 3181142) (quad 3264794 3348901 3433472 3519946))) (n (n (quad 3606875 3694268 3783511 3873208) (quad 3963370 4055328 4147740 4240617)) (n (quad 4335237 4430310 4525849 4623077) (quad 4720758 4818905 4918688 5018923)))) (n (n (n (quad 5119625 5221909 5324645 5427848) (quad 5532580 5637763 5743414 5850540)) (n (quad 5958117 6066162 6175629 6285546) (quad 6395932 6507686 6619890 6732563))) (n (n (quad 6846551 6960988 7075895 7192063) (quad 7308680 7425767 7544062 7662805)) (n (quad 7782019 7902387 8023203 8144490) (quad 8266878 8389713 8513020 8637374)))))) (n (n (n (n (n (quad 8762175 8887448 9013715 9140428) (quad 9267614 9395740 9524312 9653357)) (n (quad 9783289 9913666 10044517 10176201) (quad 10308330 10440933 10574316 10708143))) (n (n (quad 10842445 10977473 11112945 11248892) (quad 11385512 11522575 11660114 11798272)) (n (quad 11936873 12075950 12215593 12355678) (quad 12496240 12637314 12778830 12920823)))) (n (n (n (quad 13063275 13206169 13349488 13493215) (quad 13637334 13781829 13926684 14071884)) (n (quad 14217414 14363259 14509405 14655838) (quad 14802544 14949510 15096723 15244170))) (n (n (quad 15391839 15539718 15687795 15836059) (quad 15984499 16133104 16281864 16430769)) (n (quad 16579809 16728975 16878258 17027649) (quad 17177140 17326723 17476390 17626134))))) (n (n (n (n (quad 17775948 17925825 18075759 18225744) (quad 18375774 18525844 18675949 18826084)) (n (quad 18976245 19126428 19276629 19426845) (quad 19577073 19727310 19877554 20027803))) (n (n (quad 20178055 20328309 20478564 20628819) (quad 20779074 20929329 21079584 21229839)) (n (quad 21380094 21530349 21680604 21830859) (quad 21981114 22131369 22281624 22431879)))) (quadraticTree 5 22582134 150255 0)))) (quadraticTree 8 27390294 150255 0)) (quadraticTree 9 65855574 150255 0))
def tailRank_105_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141245 151522)) (n (quad 162347 173738 185713 198290) (quad 211486 225320 239809 254971))))) (n (n (n (n (quad 270824 287386 304674 322707) (quad 341502 361077 381450 402639)) (n (quad 424661 447535 471278 495908) (quad 521443 547901 575299 603656))) (n (n (quad 632989 663316 694655 727024) (quad 760440 794922 830487 867153)) (n (quad 904938 943860 983936 1025185) (quad 1067624 1111271 1156144 1202261)))) (n (n (n (quad 1249639 1298297 1348252 1399522) (quad 1452125 1506079 1561401 1618110)) (n (quad 1676223 1735758 1796733 1859166) (quad 1923074 1988476 2055389 2123831))) (n (n (quad 2193820 2265374 2338510 2413247) (quad 2489602 2567593 2647238 2728555)) (n (quad 2811561 2896275 2982714 3070896) (quad 3160839 3252561 3346079 3441412)))))) (n (n (n (n (n (quad 3538577 3637592 3738475 3841244) (quad 3945916 4052510 4161043 4271533)) (n (quad 4383998 4498456 4614924 4733421) (quad 4853964 4976571 5101260 5228049))) (n (n (quad 5356955 5487997 5621192 5756558) (quad 5894113 6033875 6175861 6320090)) (n (quad 6466579 6615346 6766409 6919786) (quad 7075494 7233552 7393977 7556787)))) (n (n (n (quad 7722000 7889633 8059703 8232227) (quad 8407221 8584701 8764683 8947182)) (n (quad 9132213 9319791 9509930 9702644) (quad 9897947 10095852 10296372 10499520))) (n (n (quad 10705308 10913748 11124852 11338631) (quad 11555096 11774258 11996127 12220713)) (n (quad 12448026 12678075 12910869 13146417) (quad 13384727 13625807 13869665 14116308))))) (n (n (n (n (quad 14365743 14617977 14873016 15130866) (quad 15391533 15655022 15921338 16190486)) (n (quad 16462470 16737294 17014962 17295477) (quad 17578842 17865060 18154133 18446063))) (n (n (quad 18740852 19038501 19339011 19642383) (quad 19948617 20257713 20569671 20884491)) (n (quad 21202173 21522717 21846123 22172391) (quad 22501521 22833513 23168367 23506083)))) (quadraticTree 5 23846661 343440 2862)))) (quadraticTree 8 36256293 435024 2862)) (quadraticTree 9 241038117 1167696 2862))
theorem rank_eq_105_52 : buildWUTables 105 52 = (baseRank_105_52, tailRank_105_52) := by
  decide +kernel
private theorem baseStats_105_52 : tailBase 105 52 = (150255, 11074986, 9127872, 883543284) := by decide +kernel
private theorem plateStats_105_52 : tailPlate 105 52 = (2862, 199863) := by decide +kernel
theorem groupStats_276_105_52 : statsWU 276 105 52 = (642519, 104851278, 43504308, 19961480736) :=
  statsWU_of_cached (by decide) baseStats_105_52 plateStats_105_52 (by decide +kernel)
theorem groupStats_277_105_52 : statsWU 277 105 52 = (645381, 105644052, 43704171, 20181079134) :=
  statsWU_of_cached (by decide) baseStats_105_52 plateStats_105_52 (by decide +kernel)

def baseRank_124_60 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3964 7987 12072) (quad 20114 28274 36553 48781)) (n (quad 61182 73757 90270 107008) (quad 123972 144860 166022 187459))) (n (n (quad 212803 238467 264452 294324) (quad 324559 355158 389621 424487)) (n (quad 459757 498865 538413 578402) (quad 622200 666472 711219 759743)))) (n (n (n (quad 808772 858307 911584 965394) (quad 1019738 1077786 1136392 1195557)) (n (quad 1258385 1321793 1385782 1453390) (quad 1521597 1590404 1662783 1735777))) (n (n (quad 1809387 1886519 1964279 2042668) (quad 2124526 2207022 2290157 2376705)) (n (quad 2463898 2551737 2642930 2734772) (quad 2827264 2923048 3019483 3116570))))) (n (n (n (n (quad 3216887 3317855 3419478 3524266) (quad 3629707 3735802 3845000 3954849)) (n (quad 4065355 4178898 4293094 4407946) (quad 4525773 4644251 4763388 4885434))) (n (n (quad 5008133 5131490 5257694 5384549) (quad 5512065 5642362 5773312 5904922)) (n (quad 6039251 6174231 6309874 6448170) (quad 6587119 6726730 6868932 7011785)))) (n (n (n (quad 7155303 7301346 7448042 7595402) (quad 7745225 7895699 8046840 8200378)) (n (quad 8354569 8509426 8666618 8824461) (quad 8982973 9143754 9305188 9467290))) (n (n (quad 9631599 9796559 9962190 10129962) (quad 10298387 10467482 10638656 10810481)) (n (quad 10982979 11157490 11332654 11508490) (quad 11686277 11864715 12043828 12224826)))))) (n (n (n (n (n (quad 12406477 12588802 12772950 12957749) (quad 13143225 13330458 13518344 13706906)) (n (quad 13897163 14088071 14279658 14472874) (quad 14666743 14861290 15057404 15254169))) (n (n (quad 15451615 15650562 15850162 16050442) (quad 16252161 16454531 16657584 16862010)) (n (quad 17067089 17272850 17479922 17687645) (quad 17896053 18105706 18316012 18527002)))) (n (n (n (quad 18739175 18951999 19165510 19380138) (quad 19595419 19811386 20028408 20246081)) (n (quad 20464443 20683794 20903798 21124490) (quad 21346109 21568379 21791340 22015162))) (n (n (quad 22239637 22464802 22690766 22917381) (quad 23144689 23372730 23601424 23830810)) (n (quad 24060867 24291576 24522915 24754925) (quad 24987525 25220755 25454595 25689025))))) (n (n (n (n (quad 25924025 26159576 26395659 26632255) (quad 26869346 27106914 27344941 27583410)) (n (quad 27822304 28061606 28301300 28541370) (quad 28781800 29022575 29263680 29505100))) (n (n (quad 29746821 29988829 30231110 30473651) (quad 30716439 30959461 31202705 31446159)) (n (quad 31689811 31933650 32177665 32421845) (quad 32666180 32910660 33155275 33400016)))) (n (n (n (quad 33644874 33889840 34134906 34380064) (quad 34625306 34870625 35116014 35361466)) (n (quad 35606975 35852535 36098140 36343785) (quad 36589465 36835175 37080911 37326669))) (n (n (quad 37572445 37818236 38064039 38309851) (quad 38555670 38801494 39047321 39293150)) (n (quad 39538980 39784810 40030640 40276470) (quad 40522300 40768130 41013960 41259790))))))) (quadraticTree 8 41505620 245830 0)) (quadraticTree 9 104438100 245830 0))
def tailRank_124_60 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240008 255252))))) (n (n (n (n (quad 271208 287898 305341 323560) (quad 342574 362406 383075 404604)) (n (quad 427012 450322 474553 499728) (quad 525866 552990 581119 610276))) (n (n (quad 640480 671754 704117 737592) (quad 772198 807958 844891 883020)) (n (quad 922364 962946 1004785 1047904) (quad 1092322 1138062 1185143 1233588)))) (n (n (n (quad 1283416 1334650 1387309 1441416) (quad 1496990 1554054 1612627 1672732)) (n (quad 1734388 1797618 1862441 1928880) (quad 1996954 2066686 2138095 2211204))) (n (n (quad 2286032 2362602 2440933 2521048) (quad 2602966 2686710 2772299 2859756)) (n (quad 2949100 3040354 3133537 3228672) (quad 3325778 3424878 3525991 3629140)))))) (n (n (n (n (n (quad 3734344 3841626 3951005 4062504) (quad 4176142 4291942 4409923 4530108)) (n (quad 4652516 4777170 4904089 5033296) (quad 5164810 5298654 5434847 5573412))) (n (n (quad 5714368 5857738 6003541 6151800) (quad 6302534 6455766 6611515 6769804)) (n (quad 6930652 7094082 7260113 7428768) (quad 7600066 7774030 7950679 8130036)))) (n (n (n (quad 8312120 8496954 8684557 8874952) (quad 9068158 9264198 9463091 9664860)) (n (quad 9869524 10077106 10287625 10501104) (quad 10717562 10937022 11159503 11385028))) (n (n (quad 11613616 11845290 12080069 12317976) (quad 12559030 12803254 13050667 13301292)) (n (quad 13555148 13812257 14072639 14336315) (quad 14603305 14873630 15147310 15424365))))) (n (n (n (n (quad 15704815 15988679 16275976 16566725) (quad 16860944 17158651 17459864 17764600)) (n (quad 18072876 18384709 18700115 19019110) (quad 19341710 19667930 19997785 20331290))) (n (n (quad 20668459 21009306 21353845 21702089) (quad 22054051 22409744 22769180 23132371)) (n (quad 23499329 23870065 24244590 24622915) (quad 25005050 25391005 25780790 26174414)))) (n (n (n (quad 26571886 26973215 27378409 27787476) (quad 28200424 28617260 29037991 29462624)) (n (quad 29891165 30323620 30759995 31200295) (quad 31644525 32092690 32544794 33000841))) (n (n (quad 33460835 33924779 34392676 34864529) (quad 35340340 35820111 36303844 36791540)) (n (quad 37283200 37778825 38278415 38781970) (quad 39289490 39800975 40316425 40835840))))))) (quadraticTree 8 41359220 527345 3965)) (quadraticTree 9 305777140 1542385 3965))
theorem rank_eq_124_60 : buildWUTables 124 60 = (baseRank_124_60, tailRank_124_60) := by
  decide +kernel
private theorem baseStats_124_60 : tailBase 124 60 = (245830, 21426860, 17646690, 2020682950) := by decide +kernel
private theorem plateStats_124_60 : tailPlate 124 60 = (3965, 326960) := by decide +kernel
theorem groupStats_346_124_60 : statsWU 346 124 60 = (1130025, 229212685, 90558770, 54514455905) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)

end Koala7000.Anchor25QCert
